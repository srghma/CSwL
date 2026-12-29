import CSwLMeta
import Bib
import Mathlib.Tactic.Use
import CSwL.Logic.PL
import CSwLCompat

open Verso.Genre Manual
open CSwLMeta

set_option verso.code.warnLineLength 100

#doc (Manual) "First-Order Logic" =>
%%%
tag := "fol"
file := "FOL"
%%%

```lean
namespace FOL
```

# Introduction
%%%
tag := "fol-intro"
%%%

If we use propositional logic to formalize the sentence "Every apple is red", we would have a propositional letter, an indivisible atom that would not allow us to capture the idea of the quantifier and the declared dependency between the _things_ that are apples and the color of those same _things_. Predicate logic, also called first-order logic (FOL), adds the following ingredients to the syntax of propositional logic:

* Terms to represent individuals of a domain;
* Basic propositions will be `n`-ary predicates over terms;
* Universally quantified formulas, `∀` followed by a variable and a formula;
* Existentially quantified formulas, `∃` followed by a variable and a formula.


# Syntax of FOL
%%%
tag := "fol-syntax"
%%%

Our syntax will have two main elements, *terms* and *formulas*. As we did in section {cref "pl-syntax"}[], our syntax will be formalized as inductive types.

_Terms_ can be variables or functions applied to other terms. A variable carries a name and an index (a list of natural numbers used to generate "new" variables from a given variable):

```lean
structure Variable where
  name : String
  index : List Nat
  deriving DecidableEq, Repr

def Variable.toText : Variable → String
  | ⟨name, []⟩ => name
  | ⟨name, [i]⟩ => s!"{name}{i}"
  | ⟨name, is⟩ =>
    name ++ String.intercalate "_" (is.map toString)

instance : ToString Variable := ⟨Variable.toText⟩

def x : Variable := ⟨"x", []⟩
def y : Variable := ⟨"y", []⟩
def z : Variable := ⟨"z", []⟩
```

The `deriving Repr` directive generates, as in chapter {cref "lean"}[], an instance of {lean}`Repr`, which `#eval` uses to display the value as a Lean term, showing its structure. To display a variable in the usual logic notation, we also implement an instance of the {lean}`ToString` class, which converts a value into a `String`. When a type has both instances, `#eval` uses the `Repr` one; to see the notation, we write `#eval toString`. The `s!"…"` strings work like the `f!"…"` ones from chapter {cref "lean"}[], but produce a `String`.

```lean
#eval Variable.mk "x" [1]
#eval toString <| Variable.mk "x" [1]
```

In the second `#eval`, the `<|` operator, which we already used in chapter {cref "lean"}[], applies the function on its left to everything on its right and avoids parentheses.

Terms denote objects in the domain, and different terms can denote the same object, such as the terms `(5 + 3) × 4`, `8 × 4`, and `32`. To represent terms more complex than just variables, the solution is to introduce function symbols for operations between terms.

```lean
inductive Term where
  | var (v : Variable)
  | struct (name : String) (args : List Term)
  deriving Repr

def Term.toText : Term → String
  | .var v => toString v
  | .struct name [] => name
  | .struct name args =>
    name ++ "[" ++
      String.intercalate "," (args.map Term.toText) ++ "]"

instance : ToString Term := ⟨Term.toText⟩

def tx : Term := .var x
def ty : Term := .var y
def tz : Term := .var z
def tf : Term := .struct "f" [tx, .struct "g" [ty]]
```

Constants can be represented as functions with zero arity, that is, with an empty list of arguments, {lean}`Term.struct "c" []`.

:::dev "Alexandre (arademaker)"
Nothing stopping us for using symbols with inconsistent arity, say `R[x,y]` and `R[x,y,z]` in the same formula. We could define a structure for holding the number and its arity (say `PredSymbol`) and implement a function for checking if a formula is well-formed.
:::

*Formulas* will use the same connectives as propositional logic, but we will add the existential and universal quantifiers. The name first-order logic comes from the idea that we are quantifying over individuals of a domain, first-order objects. The type `Formula α` is parameterized by the type of terms that fill the predicates. If we use `Formula Variable`, our terms are only variables. If we use `Formula Term`, we have our complete syntax with arbitrary terms.

```lean
inductive Formula (α : Type) where
  | atom (name : String) (args : List α)
  | eq (t1 t2 : α)
  | top
  | bot
  | neg (f : Formula α)
  | impl (f1 f2 : Formula α)
  | equi (f1 f2 : Formula α)
  | conj (f1 f2 : Formula α)
  | disj (f1 f2 : Formula α)
  | forall_ (v : Variable) (f : Formula α)
  | exists_ (v : Variable) (f : Formula α)
  deriving Repr
```

Conjunction and disjunction are binary, and `top` and `bot` are their own constructors, just as we did for propositional formulas.

Note that the {lean}`Formula` type is different from the {lean}`PL.Formula` type defined in section {cref "pl-syntax"}[], each in its own `namespace`. Once again, we are using Lean as a metalanguage to implement FOL. In dependent types, we do not make the distinction between terms and formulas. As we saw in chapter {cref "lean"}[], in Lean every expression is a term and every term has a type. So when we speak of terms, we may be referring to the Lean term that can represent a {lean}`Formula` or a {lean}`Term` of FOL.

Also as we did for {lean}`PL.Formula`, the functions below introduce the n-ary notations for {name}`Formula.conj` and {name}`Formula.disj`.

```lean
def Formula.conjs {α : Type} : List (Formula α) → Formula α
  | [] => .top
  | [f] => f
  | f :: fs => .conj f (Formula.conjs fs)

def Formula.disjs {α : Type} : List (Formula α) → Formula α
  | [] => .bot
  | [f] => f
  | f :: fs => .disj f (Formula.disjs fs)
```

As for {name}`Variable` and {name}`Term`, `#eval` on a formula displays its constructor tree, and a {lean}`ToString` instance gives a more readable notation. Note that the instance requires the type `α` to also have a `ToString` instance, which we already implemented for {name}`Variable` and {name}`Term`.

```lean
def Formula.toText {α} [ToString α] : Formula α → String
  | .atom name [] => name
  | .atom name args =>
    name ++ "[" ++
      String.intercalate ", " (args.map toString) ++ "]"
  | .eq t1 t2 => s!"{t1} = {t2}"
  | .neg f => s!"~{f.toText}"
  | .impl f1 f2 =>
    s!"({f1.toText} ==> {f2.toText})"
  | .equi f1 f2 =>
    s!"({f1.toText} <=> {f2.toText})"
  | .top => "⊤"
  | .bot => "⊥"
  | .conj f1 f2 =>
    s!"({f1.toText} & {f2.toText})"
  | .disj f1 f2 =>
    s!"({f1.toText} | {f2.toText})"
  | .forall_ v f => s!"∀{v} {f.toText}"
  | .exists_ v f => s!"∃{v} {f.toText}"

instance {α} [ToString α] : ToString (Formula α) :=
  ⟨Formula.toText⟩
```

Next, `R_reflexive` expresses that the predicate `R` is reflexive, while `R_simetric` expresses that it is symmetric. Note that for these two examples, we use only variables, so {lean}`Formula Variable` suffices.

```lean
def R_reflexive : Formula Variable :=
  .forall_ x (.atom "R" [x, x])

def R_simetric : Formula Variable :=
  .forall_ x (.forall_ y
    (.impl (.atom "R" [x, y]) (.atom "R" [y, x])))
```

Just as we defined in section {cref "pl-syntax"}[], we call a first-order language the set of all formulas that can be constructed from a vocabulary of predicate and function symbols.

::::exercise (rating := 2) (name := "ex-fol-translate")
Consider the first-order language with the vocabulary defined by the symbols below.

- `R(x,y)` - `x` respects `y`
- `M(x,y)` – `x` is enrolled in course `y`
- `P(x)` – `x` is a professor
- `A(x)` – `x` is a student
- `D(x)` – `x` is a course
- `Maria` - a constant denoting the person named Maria.

Let us translate each of the following sentences into formulas in first-order logic.

- (`Fa`) Maria respects all professors.
- (`Fb`) Some professors respect Maria.
- (`Fc`) Maria respects herself.
- (`Fd`) No student is enrolled in every course.
- (`Fe`) There are no courses in which every student is enrolled.
- (`Ff`) There are no courses without enrolled students.

```lean
namespace ExSchool
def R (tx ty : Term) : Formula Term := .atom "R" [tx, ty]
def M (tx ty : Term) : Formula Term := .atom "M" [tx, ty]

def P (tx : Term) : Formula Term := .atom "P" [tx]
def A (tx : Term) : Formula Term := .atom "A" [tx]
def D (tx : Term) : Formula Term := .atom "D" [tx]

def Maria : Term := .struct "Maria" []

def Fa : Formula Term :=
  solution!( .forall_ x (.impl (P tx) (R Maria tx)) )

def Fb : Formula Term :=
  solution!( .exists_ x (.conj (P tx) (R tx Maria)) )

def Fc : Formula Term :=
  solution!(R Maria Maria)

def Fd : Formula Term :=
  solution!(
   .neg (.exists_ x (.conj (A tx)
    (.forall_ y (.impl (D ty) (M tx ty))))) )

def Fe : Formula Term :=
  solution!(
   .neg (.exists_ x (.conj (D tx)
    (.forall_ y (.impl (A ty) (M ty tx))))) )

def Ff : Formula Term :=
  solution!(
     .neg (.exists_ x (.conj (D tx)
      (.neg (.exists_ y (.conj (A ty) (M ty tx)))))) )

end ExSchool
```
::::


In a formula `∀x F` (or `∃x F`), the quantifier binds every occurrence of `x` in `F` that is not already bound by an inner `∀x` (or `∃x`) inside `F`. A formula is *open* if it has at least one free occurrence of a variable, and *closed* (also called a *sentence*) otherwise. For example, `(P[x] ∧ ∃x, R[x,x])` is open, as the `x` in `P[x]` is outside the scope of `∃x`. However, `∃y (P[y] ∧ ∃x R[x,x])` is a sentence.

::::details "Binding and c-command"
Binding can also be described by the parse tree of the formula. In the tree for `P[x] ∧ ∀x (Q[x] → R[x,y])`, the quantifiers and connectives are leaves, alongside the atomic formulas.

:::diagramWithAlt
```diagram (cssWidth := "14em") (texWidth := "10em")
CSwLMeta.Diagrams.bindingTree
```

```
            •
     ┌──────┼──────┐
   P[x]     ∧      •
               ┌───┴───┐
               ∀x      •
                   ┌───┼────┐
                  Q[x] →  R[x,y]

The root has three children: P[x], ∧, and an internal node. This node has children ∀x and another internal node, whose children are Q[x], →, and R[x,y].
```
:::

The `∀x` binds the occurrences of `x` in `Q[x]` and in `R[x,y]`, which are below its sibling in the tree, but not the one in `P[x]`, which is outside that branch. This relation between a node and the nodes below its siblings is called *c-command*. It comes from natural language syntax, and we will return to it in {cref "parsing"}[].
::::

Collecting the free variables of a formula is a recurring operation. Below, we define the `freeVars` function, which takes as a parameter a function that extracts the variables from a term. For {lean}`R_reflexive`, we only need a function that turns a variable into a singleton list containing itself. For formulas that may contain complex terms, {lean}`Formula Term`, our function will have to traverse the entire term collecting the variables. In quantifiers, `filter` keeps only the variables different from the variable introduced by the quantifier.

```lean
def Formula.freeVars {α} (vars : α → List Variable) :
    Formula α → List Variable
  | .atom _ args => (args.map vars).flatten
  | .eq t1 t2 => vars t1 ++ vars t2
  | .top => []
  | .bot => []
  | .neg f => f.freeVars vars
  | .impl f1 f2 => f1.freeVars vars ++ f2.freeVars vars
  | .equi f1 f2 => f1.freeVars vars ++ f2.freeVars vars
  | .conj f1 f2 => f1.freeVars vars ++ f2.freeVars vars
  | .disj f1 f2 => f1.freeVars vars ++ f2.freeVars vars
  | .forall_ v f => (f.freeVars vars).filter (· != v)
  | .exists_ v f => (f.freeVars vars).filter (· != v)
```

:::exercise (rating := 1) (name := "ex-fol-freevars")
Complete the statement of the example with the term that makes it possible to prove the example using only the {tactic}`native_decide` tactic.

```lean
def F : Formula Variable :=
  .exists_ x
    (.conj (.disj (.atom "R" [x, y]) (.atom "S" [x, y, z]))
           (.atom "P" [x]))

example : F.freeVars (fun x => [x]) = solution!([y, y, z]) :=
  solution!(by native_decide)
```
:::

:::exercise (rating := 1) (name := "ex-fol-closedform")
Complete the code of the `closedForm` function below, which checks whether a formula is closed. Here each term is a variable, so extracting the variables of a term is returning it in a one-element list. Closed formulas are those whose list of free variables is empty.

```lean
def closedForm (f : Formula Variable) : Bool :=
  solution!((f.freeVars (fun x => [x])).isEmpty)
```
:::

:::exercise (rating := 1) (name := "ex-fol-remove-impl_equiv")
Implications and equivalences can be seen as abbreviations, since they are defined from negation, conjunction, and disjunction — the same equivalences used in propositional logic. Write a function `minimal` that replaces each formula with an equivalent one without occurrences of `impl` or `equi`. Note that the function does not depend on the type `α`.

```lean
def Formula.minimal {α : Type} (frm : Formula α) : Formula α :=
  solution!(
    match frm with
    | .atom name as => .atom name as
    | .eq t1 t2 => .eq t1 t2
    | .top => .top
    | .bot => .bot
    | .neg f => .neg (minimal f)
    | .impl f1 f2 =>
      .disj (.neg (minimal f1)) (minimal f2)
    | .equi f1 f2 =>
      let g1 := minimal f1
      let g2 := minimal f2
      .conj (.disj (.neg g1) g2) (.disj (.neg g2) g1)
    | .conj f1 f2 =>
      .conj (minimal f1) (minimal f2)
    | .disj f1 f2 =>
      .disj (minimal f1) (minimal f2)
    | .forall_ v f => .forall_ v (minimal f)
    | .exists_ v f => .exists_ v (minimal f))
```
:::

:::exercise (rating := 2) (name := "ex-fol-nnf")
Every formula of predicate logic can be transformed into an equivalent one in *negation normal form* (NNF), where negations only occur in front of atoms. The recipe is to "push" negations through quantifiers via `¬ ∀x F ≡ ∃x ¬F` and `¬ ∃x F ≡ ∀x ¬F`, and through disjunctions and conjunctions via De Morgan's laws: `¬(F1 ∧ F2) ≡ ¬F1 ∨ ¬F2` and `¬(F1 ∨ F2) ≡ ¬F1 ∧ ¬F2`. Finally, `¬¬F ≡ F` eliminates double negation. Complete the code of the `nnf` function.

Hint: the recipe above tells us what to do with negation in front of some subformula. This suggests two functions, one for each situation in which a subformula can appear. The two call each other mutually, which is why they go in a `mutual` block.

- `nnfPos f` returns the NNF of `f`;
- `nnfNeg f` returns the NNF of `¬f`.

Handle `impl` and `equi` directly in both functions, without going through {name}`Formula.minimal`. And again, observe that the function does not depend on the type `α`.

```lean
mutual
def nnfPos {α} (frm : Formula α) : Formula α :=
 solution!(
  match frm with
  | .atom n as => .atom n as
  | .eq t1 t2 => .eq t1 t2
  | .top => .top
  | .bot => .bot
  | .neg f => nnfNeg f
  | .impl f1 f2 => .disj (nnfNeg f1) (nnfPos f2)
  | .equi f1 f2 =>
    .conj (.disj (nnfNeg f1) (nnfPos f2))
          (.disj (nnfNeg f2) (nnfPos f1))
  | .conj f1 f2 => .conj (nnfPos f1) (nnfPos f2)
  | .disj f1 f2 => .disj (nnfPos f1) (nnfPos f2)
  | .forall_ v f => .forall_ v (nnfPos f)
  | .exists_ v f => .exists_ v (nnfPos f))

def nnfNeg {α} (frm : Formula α) : Formula α :=
 solution!(
  match frm with
  | .atom n as => .neg (.atom n as)
  | .eq t1 t2 => .neg (.eq t1 t2)
  | .top => .bot
  | .bot => .top
  | .neg f => nnfPos f
  | .impl f1 f2 => .conj (nnfPos f1) (nnfNeg f2)
  | .equi f1 f2 =>
    .disj (.conj (nnfPos f1) (nnfNeg f2))
          (.conj (nnfPos f2) (nnfNeg f1))
  | .conj f1 f2 => .disj (nnfNeg f1) (nnfNeg f2)
  | .disj f1 f2 => .conj (nnfNeg f1) (nnfNeg f2)
  | .forall_ v f => .exists_ v (nnfNeg f)
  | .exists_ v f => .forall_ v (nnfNeg f))
end

def Formula.nnf {α : Type} (f : Formula α) : Formula α :=
  solution!(nnfPos f)
```
:::

A term `t` is *free for* the variable `v` in the formula `F` if every free occurrence of `v` in `F` can be replaced by `t` without any of the variables of `t` becoming bound. That is, no free occurrence of `v` in `F` is in the scope of a quantifier whose variable `u` occurs in `t`. For example, `y` is free for `x` in `P[x] → ∀x P[x]`: the only free occurrence of `x`, the one in `P[x]`, is not in the scope of any quantifier. But the same term is not free for `x` in `∀y R[x,y] → ∀x R[x,x]`, because the free occurrence of `x` in `R[x,y]` is in the scope of `∀y`. The `∀x` on the right does not interfere: the occurrences of `x` that it binds are not free and would not be replaced. Similarly, `g[x,y]` is not free for `x` in `∀y R[x,y] → ∀x R[x,x]`, since it contains `y`.

A term that is free for a variable `v` can be substituted into the free occurrences of `v` without a change in meaning. Substitution acts only on free occurrences; bound occurrences, such as those of `x` in `∀x R[x,x]`, do not change. Consider the open formula `∀y R[x,y] → ∀x R[x,x]`. If we replace the free occurrence of `x` in this formula with `y`, we obtain a closed formula `∀y R[y,y] → ∀x R[x,x]`; a variable ended up being captured. If `t` is not free for `v` in `F`, we can always rename the bound variables of `F` to ensure that substituting `t` for `v` in `F` has the correct meaning. Although `g[x,y]` is not free for `x` in `∀y R[x,y] → ∀x R[x,x]`, the term is free for `x` in `∀z R[x,z] → ∀x R[x,x]`, which is a so-called *alphabetic variant* (different names for the bound variables) of the original formula.

The `isVar` function checks whether a term is a variable. The `varsInTerm` and `varsInTerms` functions return the list of variables that occur in a term or in a list of terms, without duplicates.

```lean
def isVar : Term → Bool
  | .var _ => true
  | .struct _ _ => false

mutual
def varsInTerm : Term → List Variable
  | .var v => [v]
  | .struct _ ts => varsInTerms ts

def varsInTerms (ts : List Term) : List Variable :=
  ts.map varsInTerm |>.flatten |>.eraseDups
end
```

::::exercise (rating := 2) (name := "ex-fol-vars-in-formula")
Implement the `varsInForm` function that returns the list of all variables that occur in a formula. Return the list without duplicates, as in `varsInTerm` and `varsInTerms`.

```lean
def Formula.varsInForm (frm : Formula Term) : List Variable :=
  solution!(
   let tmp :=
    match frm with
    | .atom _ args => varsInTerms args
    | .eq t1 t2 => varsInTerms [t1, t2]
    | .top => []
    | .bot => []
    | .neg f => f.varsInForm
    | .impl f1 f2 => f1.varsInForm ++ f2.varsInForm
    | .equi f1 f2 => f1.varsInForm ++ f2.varsInForm
    | .conj f1 f2 => f1.varsInForm ++ f2.varsInForm
    | .disj f1 f2 => f1.varsInForm ++ f2.varsInForm
    | .forall_ v f => v :: f.varsInForm
    | .exists_ v f => v :: f.varsInForm
   tmp.eraseDups)
```
::::


::::exercise (rating := 1) (name := "ex-fol-free-vars-in-form")
Complete the definition of `freeVarsInForm`, which returns the list of variables with free occurrences in a formula that contains terms beyond variables.

```lean
def Formula.freeVarsInForm (f : Formula Term) : List Variable :=
  solution!(f.freeVars varsInTerm)
```
::::


::::exercise (rating := 1) (name := "ex-fol-open-form")
Complete the `openForm` function, which checks whether a formula is open. Reuse the previous functions.

```lean
def openForm (f : Formula Term) : Bool :=
  solution!(!f.freeVarsInForm.isEmpty)
```
::::


# Semantics of FOL
%%%
tag := "fol-semantics"
%%%

In section {cref "pl"}[], a valuation of propositional symbols allows us to determine the truth value of a formula. In FOL, this role falls to a _structure_, which gives meaning to the symbols of the language's vocabulary (or signature): the predicate and function symbols, each with its arity.

A structure $`\mathcal A` is like a dictionary for translating the first-order language $`L`. It tells us what collection of things the symbols `∀` and `∃` quantify over, that is, the domain $`D`, and, by means of an _interpretation_ $`I`, associates the predicate symbols of $`L` with relations on the domain and the function symbols with functions on the domain. Formally, the structure is the pair $`\mathcal A = (D, I)`. When it is necessary to separate the interpretation of function symbols, we will write the triple $`\mathcal A = (D, I, F)`, as we will do in the section on logical consequence.

However, our terms may contain variables, so we also need to interpret variables as elements of the domain. An _assignment_ $`g` maps variables to elements of the domain, and the `Assign` type represents it. The `Assign.update` function updates an assignment by associating the variable `v` with a new element `d`; we normally write $`g[v := d]` to represent this idea. That is, $`g[v := d]` is equal to $`g`, except when given $`v`: in this case it returns $`d`, and for any other variable it returns the value that $`g` would return.

```lean
def Assign (D : Type) := Variable → D

def Assign.update {D : Type}
  (g : Assign D) (v : Variable) (d : D) : Assign D :=
  fun w => if w = v then d else g w
```

The idea is demonstrated in the following examples. Over a domain of natural numbers, starting from an initial assignment in which every variable is mapped to `0`, we can update it indicating that if the variable `x` is passed, it should now be associated with the value `1`.

```lean
def g0 : Assign Nat  := λ x ↦ 0
def g1 : Assign Nat  := g0.update x 1

#eval [g0 x, g0 y, g1 x, g1 y]
```

Having defined the variable mapping, we now define the `FInterp` type for the interpretation of terms as elements of a domain `D`.

```lean
abbrev FInterp (D : Type) := String → List D → D
```

From {lean}`FInterp`, we define the interpretation of a term in the `liftAssign` function, recursive on the structure of the term. Our recursion is similar to {name}`varsInTerm`, evaluating each argument and combining the results to interpret the function symbols. Note that `fint name` has type `List D → D` and `(args.map (liftAssign fint g))` will return a term of type `List D`.

```lean
def liftAssign {D : Type} (fint : FInterp D) (g : Assign D) : Term → D
  | .var v => g v
  | .struct name args => fint name (args.map (liftAssign fint g))
```

Now we can define when a formula $`α` is true in a structure $`\mathcal A`. We write $`\mathcal A ⊨ α [g]` to say that $`\mathcal A` _satisfies_ $`α` under the assignment $`g`: the result depends on the interpretation of the symbols of $`α` given by $`\mathcal A` and on the assignment of variables to domain elements given by $`g`. When $`α` is closed, the result does not depend on $`g`, and we write simply $`\mathcal A ⊨ α`. The satisfaction relation, between a structure and a formula, should not be confused with logical consequence, a relation between formulas, $`β ⊨ α`, or between a list of formulas and a formula, $`\Delta ⊨ α`, which we will define later.

The `Interp` type defines what the interpretation of predicate symbols and their arguments into a Boolean value is.

```lean
abbrev Interp (D : Type) := String → List D → Bool
```

Next, we define how to evaluate formulas. As in section {cref "pl"}[], the definition computes a `Bool` result. The quantifier clauses are the ones that alter the assignment of values to variables. `∀v F` holds when `F` holds for every choice of value for `v`, and `∃v F` when it holds for at least one.

Here the difference from propositional logic appears. In our implementation, to evaluate a formula with a quantifier it is necessary to traverse the domain, and traversing requires the domain to be enumerable and finite. For this reason, `eval` takes an extra argument, `dom`, and uses `List.all` and `List.any`, computable versions of `∀` and `∃`. In FOL, domains do not need to be finite, but there is no decision procedure for evaluating formulas in infinite and non-enumerable domains.

A formula `Formula α` has terms of type `α`, which can be `Variable` or `Term`. When the terms are just variables, it suffices to look up `g`; when they are structured terms, it will be necessary to lift, with `liftAssign`, a mapping from variables to the domain into a mapping from terms to the domain. Instead of writing two evaluation functions, we pass this task as a parameter `tval`, in the same way that {name}`Formula.freeVars` received the function that extracts the variables from a term.

```lean
def Formula.eval {D α : Type} [DecidableEq D]
    (f : Formula α)
    (dom : List D) (I : Interp D)
    (g : Assign D) (tval : Assign D → α → D) : Bool :=
  match f with
  | .atom name args => I name (args.map (tval g))
  | .eq t1 t2 => tval g t1 == tval g t2
  | .top => true
  | .bot => false
  | .neg f => !(f.eval dom I g tval)
  | .impl f1 f2 =>
    !(f1.eval dom I g tval) || f2.eval dom I g tval
  | .equi f1 f2 =>
    f1.eval dom I g tval == f2.eval dom I g tval
  | .conj f1 f2 =>
    f1.eval dom I g tval && f2.eval dom I g tval
  | .disj f1 f2 =>
    f1.eval dom I g tval || f2.eval dom I g tval
  | .forall_ v f =>
    dom.all fun d => f.eval dom I (g.update v d) tval
  | .exists_ v f =>
    dom.any fun d => f.eval dom I (g.update v d) tval
```

For `Formula Variable`, the interpretation of `Variable` is `g` itself.

```lean
def varVal {D : Type} (g : Assign D) (v : Variable) : D := g v
```

Let us consider a FOL language, taken from {citep Bib.enderton2001}[], with a single binary predicate symbol, `E`. We will call this language `L₁`. A structure for `L₁` must contain a domain of discourse `D`, formed by entities, and an interpretation for `E`. The domain has four objects, and a single binary relation to interpret the symbol `E` of the language `L₁`.

```lean
inductive Vertex where
  | a | b | c | d
deriving Repr, DecidableEq

def edge : Vertex → Vertex → Bool
  | .a, .b => true
  | .b, .a => true
  | .b, .c => true
  | .c, .c => true
  | _,  _  => false
```

The inductive type {name}`Vertex` determines what the objects of our domain are. To evaluate a quantified formula, however, it will be necessary to traverse the domain, and for that it must be available in a traversable collection; we will use a list. Thus, the inductive type declares the domain, and the list presents it in the order in which it will be traversed.

```lean
def vertices : List Vertex := [.a, .b, .c, .d]

theorem mem_vertices (v : Vertex) : v ∈ vertices := by
  cases v <;> decide
```

The theorem {name}`mem_vertices` guarantees that all elements of type `Vertex` are in the list. The `decide` tactic is combined with `cases v`, which opens a case per constructor, checking the four cases one by one.

A domain with a single binary predicate can be viewed as a directed graph: the objects are the vertices, and `E x y` holds when there is an edge from `x` to `y`.

:::diagramWithAlt
```diagram (cssWidth := "22em") (texWidth := "16em")
CSwLMeta.Diagrams.edgeGraph
```

```
             ┌───┐
             │   ↓
   a ⇄ b ──→ c ──┘    d

The graph has four vertices: a, b, c, and d. There is an edge from a to b and another from b to a. There is an edge from b to c, and a loop from c to itself. Vertex d is isolated: no edge leaves it, and none arrives at it.
```
:::

Next, `intB` interprets the predicate `E` as the relation in the model {name}`edge`.

```lean
def intB : Interp Vertex
  | "E", [x, y] => edge x y
  | _, _ => false
```

An important observation is that names outside the list, or used with the wrong number of arguments, receive {lean}`false`. This means that ill-formed formulas, such as `∃ x E[x]` with the predicate `E` being used with a single argument, will silently evaluate to {lean}`false`.

Finally, we can declare some formulas to evaluate in our structure.

```lean
def E (s t : Variable) : Formula Variable :=
  .atom "E" [s, t]

def someVertexUnreached : Formula Variable :=
  .exists_ x (.forall_ y (.neg (E y x)))

def everyVertexHasSuccessor : Formula Variable :=
  .forall_ x (.exists_ y (E x y))

def someVertexLoops : Formula Variable :=
  .exists_ x (E x x)

def edgeIsSymmetric : Formula Variable :=
  .forall_ x (.forall_ y (.impl (E x y) (E y x)))
```

The first sentence corresponds to the statement that there exists a vertex to which no edge points. It is true, and the witness is node `d`. The second is false for the same reason: no edge leaves `d`. The third is true because of the loop at `c`. The fourth is false: there is an edge from `b` to `c`, but not from `c` to `b`. It is worth noting how the first one sounds more complicated in natural language than the symbolic version.

When we evaluate closed formulas, without free variables, the assignment `g` is irrelevant, but we still need to provide some assignment to {name}`Formula.eval`.

```lean
def g : Assign Vertex :=
  fun _ => .a

#eval (someVertexUnreached.eval vertices intB g varVal,
       everyVertexHasSuccessor.eval vertices intB g varVal,
       someVertexLoops.eval vertices intB g varVal,
       edgeIsSymmetric.eval vertices intB g varVal)
```

Next, we will use the {lean}`Fin` type, which constructs a type of natural numbers smaller than an upper bound. {lean}`Fin 2` corresponds to the natural numbers less than `2`. When we write {lean}`(1 : Fin 2)`, the instance {lean}`OfNat (Fin 2) 1` normalizes the literal by storing the remainder of the division {lean}`1 % 2`.

```lean
example : (3 : Fin 2) = 1 := rfl
example : ⟨0, by omega⟩ = (0 : Fin 2) := rfl
example : Fin.mk 0 (by omega) = (0 : Fin 2) := rfl
```

Using the `Fin.mk n` constructor (or the anonymous constructor `⟨...⟩`), we have to pass a proof that the given number is less than the type's bound. Below, we cannot construct a proof that `3 < 2`.

```lean +error
example : ⟨3, by omega⟩ = (3 : Fin 2) := rfl
```

:::exercise (rating := 1) (name := "ex-fol-model")
Complete the definition of the interpretations `int₁` and `int₂` that allow the examples to be proved with the {tactic}`native_decide` tactic. Note that our domain contains only 3 values; this should not be changed.

```lean
namespace ExModel

abbrev Values := Fin 3
def dom : List Values := [0, 1, 2]

def int₁ (name : String) (as : List Values) : Bool :=
 solution!(
   match name, as with
   | "P", [x]   => [1].contains x
   | "R", [x,y] => [(0,0),(1,0)].contains (x,y)
   | _  , _     => false)

def int₂ (name : String) (as : List Values) : Bool :=
 solution!(
   match name, as with
   | "P", [x]   => [0,1].contains x
   | "R", [x,y] => [(0,0),(1,0)].contains (x,y)
   | _  , _     => false)

def P (x : Variable) : Formula Variable :=
  .atom "P" [x]

def R (x y : Variable) : Formula Variable :=
  .atom "R" [x, y]

def α₁ : Formula Variable :=
  .exists_ x (.conj (P x) (R x x))

def α₂ : Formula Variable :=
  .forall_ x (.impl (P x) (.exists_ y (R x y)))

def α₃ : Formula Variable :=
  .forall_ x (.impl (.exists_ y (R y x)) (R x x))

def g0 : Assign Values :=
  fun _ => 0

example : α₁.eval dom int₁ g0 varVal = false :=
  solution!(by native_decide)

example : α₂.eval dom int₂ g0 varVal :=
  solution!(by native_decide)

example : α₃.eval dom int₁ g0 varVal :=
  solution!(by native_decide)

end ExModel
```
:::

:::exercise (rating := 2) (name := "ex-fol-weak-strong")
In this exercise, we want to show that:

1. `∀ x, Ax ∧ Bx` means something stronger than `∀ x, Ax → Bx` (every A is B).
2. `∃ x, Ax → Bx` is weaker than `∃ x, Ax ∧ Bx` (some A are B).

To confirm (1), complete the definition of `int₁` by constructing an interpretation where `∀ x, Ax → Bx` is true but `∀ x, Ax ∧ Bx` is false. That is, the structure `(dom, int₁)` is a model of `∀ x, Ax → Bx` that does not satisfy the stronger constraint `∀ x, Ax ∧ Bx`. To confirm (2), complete `int₂` with an interpretation where `∃ x, Ax → Bx` is true but `∃ x, Ax ∧ Bx` is false.

All examples must be proved using only the {tactic}`native_decide` tactic. Note that our domain is defined over the only two possible values of {lean}`Fin 2` and this must not be changed.

```lean
namespace ExWeakStrong

abbrev Values := Fin 2
def dom : List Values := [0, 1]

def int₁ (name : String) (as : List Values) : Bool :=
 solution!(
   match name, as with
   | "A", [x] => [0].contains x
   | "B", [x] => [0, 1].contains x
   | _  , _   => false)

def int₂ (name : String) (as : List Values) : Bool :=
 solution!(
   match name, as with
   | "A", [x] => false
   | "B", [x] => [1].contains x
   | _  , _   => false)

-- All x are A and B
def F₁ : Formula Variable :=
  .forall_ x (.conj (.atom "A" [x]) (.atom "B" [x]))

-- All A are B
def F₂ : Formula Variable :=
  .forall_ x (.impl (.atom "A" [x]) (.atom "B" [x]))

-- There is x such that, if x is A, then x is B
def F₃ : Formula Variable :=
  .exists_ x (.impl (.atom "A" [x]) (.atom "B" [x]))

-- Some A are B
def F₄ : Formula Variable :=
  .exists_ x (.conj (.atom "A" [x]) (.atom "B" [x]))

def g0 : Assign Values :=
  fun _ => 0

example : F₁.eval dom int₁ g0 varVal = false :=
  solution!(by native_decide)

example : F₂.eval dom int₁ g0 varVal :=
  solution!(by native_decide)

example : F₃.eval dom int₂ g0 varVal :=
  solution!(by native_decide)

example : F₄.eval dom int₂ g0 varVal = false :=
  solution!(by native_decide)

end ExWeakStrong
```
:::

As a second example, let us consider a language `L₂` with a structure also over the natural numbers. We need an interpretation for the function symbols, one for the relation symbol, and an assignment.

```lean
def intFNat : FInterp Nat
  | "zero",  []     => 0
  | "s",     [i]    => i + 1
  | "plus",  [i, j] => i + j
  | "times", [i, j] => i * j
  | _, _ => 0

def intNat : Interp Nat
  | "R", [i, j] => i < j
  | _,    _     => false

def g3 : Assign Nat
 | ⟨ "x", []⟩ => 1
 | ⟨ _  , _ ⟩ => 0

def zero : Term := .struct "zero" []
```

A constant is a function symbol of zero arity, like {name}`zero` above. Here are two examples of what {name}`liftAssign` computes. The value of `s[zero]` does not depend on `g`, since no variable occurs in it, but that of `plus[x, zero]` is `g x`, and changes with `g`. Note that both close by {tactic}`simp`, and not by {tactic}`rfl`. String matching is not processed by {tactic}`rfl`.

```lean
theorem s_zero_is_one (g : Assign Nat) :
    liftAssign intFNat g (.struct "s" [zero]) = 1 := by
  simp [liftAssign, intFNat, zero]

theorem plus_x_zero_is_x (g : Assign Nat) :
    liftAssign intFNat g (.struct "plus" [tx, zero]) = g x := by
  simp [liftAssign, intFNat, zero, tx]
```

Here is an example of evaluating a formula of `L₂` over the domain `[0, 1, 2, 3, 4]`. The formula says that there exists a number greater than `0`.

```lean
def frm₁ : Formula Term := .exists_ x (.atom "R" [zero, tx])
def frm₂ : Formula Term := .forall_ x (.exists_ y (.atom "R" [tx, ty]))

#eval
  let dom : List Nat := [0, 1, 2, 3, 4]
  (frm₁.eval dom intNat g3 (liftAssign intFNat),
   frm₂.eval dom intNat g3 (liftAssign intFNat))
```

It is worth highlighting the limits of our implementation. In FOL, `frm₂` over the domain of natural numbers is true. Our implementation, however, in order to be decidable, processes only finite domains, i.e., lists.

The definition of truth makes essential use of assignments, and yet, for sentences, truth or falsity does not depend on the assignment. The problem is that, when applying the definition of truth above to a sentence, for example `∀x (P[x] → ∃y R[x,y])`, the clause that handles the universal quantifier refers to the notion of truth for the formula `(P[x] → ∃y R[x,y])`, which is an open formula. To determine whether it is true, we have to know which element of the domain to associate with `x`. The situation is analogous to the interpretation of pronouns in natural languages.

1. Every master has an apprentice.
2. He has an apprentice.

Just as we defined in section {cref "pl"}[], a sentence $`α` in FOL is *valid*, $`⊨ α`, if it is true in every structure for the language of $`α`. A structure $`\mathcal A` with $`\mathcal A ⊨ α` is a *model* of $`α`. We write $`P ⊨ C` to indicate that the sentence $`C` is a logical consequence of the sentence $`P` ($`P` for premise, $`C` for conclusion). This occurs if every model of $`P` is also a model of $`C`.

But how can we judge statements of the form $`P ⊨ C`? In FOL we do not have the {name}`PL.Formula.allVals` function, which enumerates all possible valuations. Therefore, we cannot decide $`P ⊨ C`. We can refute the statement by finding a counterexample. A counterexample for $`P ⊨ C` is a structure $`\mathcal A` with $`\mathcal A ⊨ P` but $`\mathcal A ⊭ C`.


# Translation of `Formula` into `Prop`
%%%
tag := "fol-to-prop"
%%%

As we did in section {cref "pl"}[], we can now map terms of type `Formula` into `Prop`. We have {name}`Formula.eval` which computes the truth value of a formula for a given structure and assignment in {name}`Bool`; `Formula.denote` produces the proposition that the formula asserts. The type for interpretation also needs to change: {name}`Interp` returned a `Bool`, whereas `Denot` returns a `Prop`.

```lean
abbrev Denot (D : Type) := String → List D → Prop

def Formula.denote {D α : Type}
    (f : Formula α) (I : Denot D)
    (g : Assign D) (tval : Assign D → α → D) : Prop :=
  match f with
  | .atom name args => I name (args.map (tval g))
  | .eq t1 t2 => tval g t1 = tval g t2
  | .top => True
  | .bot => False
  | .neg f => ¬ f.denote I g tval
  | .impl f1 f2 => f1.denote I g tval → f2.denote I g tval
  | .equi f1 f2 => f1.denote I g tval ↔ f2.denote I g tval
  | .conj f1 f2 => f1.denote I g tval ∧ f2.denote I g tval
  | .disj f1 f2 => f1.denote I g tval ∨ f2.denote I g tval
  | .forall_ v f => ∀ d : D, f.denote I (g.update v d) tval
  | .exists_ v f => ∃ d : D, f.denote I (g.update v d) tval
```

Each case replaces a constructor of `Formula` with the corresponding connective of `Prop` — the data's `conj` becomes the proposition's `∧`, and `forall_` becomes Lean's own `∀`.

The following theorem tells us that the denotation of a formula agrees with its evaluation. However, we need a hypothesis that did not appear in propositional logic. The `eval` function decides a quantifier by traversing `dom`, so we can only expect it to agree with Lean's `∀`, which speaks of every element of type `D` — if `dom` indeed lists all of them. That is what `hdom` requires.

```lean
theorem Formula.eval_iff_denote {D α : Type} [DecidableEq D]
    (dom : List D) (hdom : ∀ d : D, d ∈ dom)
    (I : Interp D) (tval : Assign D → α → D)
    (g : Assign D) (f : Formula α) :
    f.eval dom I g tval = true ↔ f.denote (λ n as ↦ I n as = true) g tval := by
  induction f generalizing g with
  | atom name args => simp [Formula.eval, Formula.denote]
  | eq t1 t2 => simp [Formula.eval, Formula.denote]
  | top => simp [Formula.eval, Formula.denote]
  | bot => simp [Formula.eval, Formula.denote]
  | neg f ih => simp [Formula.eval, Formula.denote, ← ih]
  | impl f1 f2 ih1 ih2 =>
      simp [Formula.eval, Formula.denote, ← ih1, ← ih2]
      cases f1.eval dom I g tval <;> simp
  | equi f1 f2 ih1 ih2 =>
      simp [Formula.eval, Formula.denote, ← ih1, ← ih2]
  | conj f1 f2 ih1 ih2 =>
      simp [Formula.eval, Formula.denote, ih1, ih2]
  | disj f1 f2 ih1 ih2 =>
      simp [Formula.eval, Formula.denote, ih1, ih2]
  | forall_ v f ih =>
      simp [Formula.eval, Formula.denote, ih]
      exact ⟨fun h d => h d (hdom d), fun h d _ => h d⟩
  | exists_ v f ih =>
      simp [Formula.eval, Formula.denote, ih]
      exact ⟨fun ⟨d, _, h⟩ => ⟨d, h⟩,
             fun ⟨d, h⟩ => ⟨d, hdom d, h⟩⟩
```

The theorem {name}`mem_vertices` is exactly the hypothesis `hdom` that the theorem {name}`Formula.eval_iff_denote` asks for. The two readings of any formula, therefore, agree in that model, and no open hypothesis remains.

```lean
theorem eval_iff_denote_B (I : Interp Vertex) (g : Assign Vertex)
    (f : Formula Variable) :
    f.eval vertices I g varVal = true ↔
      f.denote (fun n as => I n as = true) g varVal :=
  Formula.eval_iff_denote vertices mem_vertices I varVal g f
```

The hypothesis `hdom` is the formal counterpart of a real limitation: we can only compute the truth value of a quantified formula when the domain is finite.

::::details "Interpretation over the Naturals is not decidable"
Consider the domain of natural numbers for interpreting the formula `∀x ∃y R[x,y]` that we saw above. It is easy to see that the formula is true. However, {name}`Formula.eval` needs a {lean}`List Nat` that contains *all* natural numbers. It is easy to accept that we would have no way to prove {lean}`∀ d : ℕ, d ∈ [0, 1, 2, 3, 4]`, justifying why the evaluation of `∀x ∃y R[x,y]` does not correspond to the denotation of this formula in `Prop`. But we can prove this statement.

```lean
theorem le_foldr_max :
    ∀ (l : List Nat) (m : Nat), m ∈ l → m ≤ l.foldr max 0
  | [],      _, hm => absurd hm (by simp)
  | a :: as, m, hm => by
    cases hm with
    | head => exact Nat.le_max_left _ _
    | tail _ hm =>
      exact Nat.le_trans (le_foldr_max as m hm)
                         (Nat.le_max_right _ _)

theorem no_list_lists_Nat (dom : List Nat) :
    ∃ n : Nat, n ∉ dom := by
  refine ⟨dom.foldr max 0 + 1, fun h => ?_⟩
  have := le_foldr_max dom _ h
  omega
```

The auxiliary lemma states that every element of a list of natural numbers is less than or equal to the maximum of the list. With it, the candidate `dom.foldr max 0 + 1` cannot be in `dom`: if it were, it would be less than or equal to the maximum, and it is greater. Therefore, the hypothesis `hdom` is unsatisfiable when `D` is `Nat`: there is no domain to provide, and evaluation cannot even begin.
::::

However, `denote` does not depend on any list. It translates the formula into a Lean proposition. Once translated, the proposition can be proved without resorting to the notion of logical consequence and constructing an interpretation.

```lean
theorem frm₂_is_valid_aux (I : Denot Nat) (g : Assign Nat)
  : frm₂.denote I g (liftAssign intFNat) ↔ (∀ a, ∃ b, I "R" [a, b]) := by
  simp [frm₂, Formula.denote, liftAssign, Assign.update, tx, ty, x, y]

theorem frm₂_is_valid (I : Denot Nat)
    (hI : ∀ i j, I "R" [i, j] ↔ i < j) (g : Assign Nat)
    : frm₂.denote I g (liftAssign intFNat) := by
  apply (frm₂_is_valid_aux I g).mpr
  intro a
  exact ⟨a + 1, (hI a (a + 1)).mpr (by omega)⟩
```

The theorem {name}`frm₂_is_valid_aux` is just translation. That is why `simp` closes the theorem, without any arithmetic. The theorem {name}`frm₂_is_valid` is what actually proves it, and it is the one that needs mathematics. The hypothesis `hI` interprets `R` as `<` in `Prop`, the witness for `∃y` is `a + 1`, and `omega` verifies that `a < a + 1`. Thus, we have {name}`Formula.eval` which computes, and therefore requires a given finite domain, and {name}`Formula.denote` which translates into `Prop`.

The {name}`Formula.denote` function allows us to define in `Prop` what valid and satisfiable formulas are, and when there is a logical consequence between two formulas.

```lean
/-- A formula is valid when it is true in every structure
and under every assignment. -/
def Formula.Valid (f : Formula Variable) : Prop :=
  ∀ (D : Type) (I : Denot D) (g : Assign D), f.denote I g varVal

/-- A formula is satisfiable when it is true in some structure
under some assignment. -/
def Formula.Satisfiable (f : Formula Variable) : Prop :=
  ∃ (D : Type) (I : Denot D) (g : Assign D), f.denote I g varVal

/-- `f ⊨ g` holds exactly when `f → g` is valid. -/
def Formula.Implies (f g : Formula Variable) : Prop :=
  (Formula.impl f g).Valid
```

::::exercise (rating := 5) (name := "ex-fol-valid")
Complete the proofs of the examples below. Note that one of the statements is not valid: for it, we will need the interpretation `intR` as a witness where the relation `R` is interpreted as the singleton set `{(0,0)}`.

```lean
namespace ExValid

def P (x : Variable) : Formula Variable := .atom "P" [x]
def R (x y : Variable) : Formula Variable := .atom "R" [x, y]

def intR : Denot Nat
  | "R", [i, j] => i = 0 ∧ j = 0
  | _, _ => False

def g : Assign Nat := fun _ => 0

example :
  (Formula.disj (.forall_ x (P x))
    (.exists_ x (.neg (P x)))).Valid := by
  solution!
   intro D I g
   simp [Formula.denote, P, Assign.update, x, varVal]
   by_contra hc
   apply hc
   left
   intro d
   by_contra hd
   exact hc (Or.inr ⟨d, hd⟩)

example :
  (Formula.impl (.exists_ x (.exists_ y (R x y)))
     (.exists_ x (.exists_ y (R y x)))).Valid := by
  solution!
   intro D I g
   simp [Formula.denote, R, Assign.update, x, y, varVal]
   intro a b hab
   exact ⟨b, a, hab⟩

example :
  (Formula.impl (.forall_ x (R x x))
     (.forall_ x (.exists_ y (R x y)))).Valid := by
  solution!
   intro D I g
   simp [Formula.denote, R, Assign.update, x, y, varVal]
   intro h a
   exact ⟨a, h a⟩

example :
  ¬ (Formula.impl (.exists_ x (R x x))
       (.forall_ x (.exists_ y (R x y)))).Valid := by
  solution!
   intro h
   have h₁ := h Nat intR g
   simp [Formula.denote, R, Assign.update, x, y, varVal, intR] at h₁
   have := h₁ 1
   omega

end ExValid
```
::::

::::exercise (rating := 5) (name := "ex-fol-consequence")
Complete the proofs of the examples below. Note that one of the logical consequences is not valid. Only for this example will we need the interpretation `intR`.

```lean
namespace ExEntailsOnlyVars

def P (x : Variable) : Formula Variable := .atom "P" [x]
def R (x y : Variable) : Formula Variable := .atom "R" [x, y]

def intR : Denot Nat
  | "R", [i, j] => i < j
  | _, _ => False

def g : Assign Nat := fun _ => 0

example : (Formula.forall_ x (P x)).Implies (.exists_ x (P x)) := by
  solution!
   intro D I g
   simp [Formula.denote, P]
   intro hh
   exact ⟨g x, hh (g x)⟩

example :
  ¬ (Formula.exists_ x (.exists_ y (R x y))).Implies
      (Formula.exists_ x (R x x)) := by
  solution!
   intro h
   have h₁ := h Nat intR g
   simp [Formula.denote, R, Assign.update, x, y, varVal, intR] at h₁
   have := h₁ 0 1
   omega

example :
  (Formula.exists_ y (.forall_ x (R x y))).Implies
    (.forall_ x (.exists_ y (R x y))) := by
  solution!
   intro D I g
   simp [Formula.denote, R, Assign.update, x, y, varVal]
   intro b hb a
   exact ⟨b, hb a⟩

end ExEntailsOnlyVars
```
::::

We defined {name}`Formula.Valid` for {lean}`Formula Variable`, where predicate arguments are only variables. In {lean}`Formula Variable`, a structure is the pair $`\mathcal A = (D, I)`, the domain and the interpretation of predicate symbols. When there are function symbols, the structure becomes the triple $`\mathcal A = (D, I, F)`, where $`F` interprets each function symbol as a function of the corresponding arity over the domain. The definition below makes this explicit: it also quantifies over {name}`FInterp`, and uses {name}`liftAssign` instead of {name}`varVal` to evaluate terms.

```lean
/-- A formula with terms is valid when it is true in every
structure `(D, I, F)` and under every assignment. -/
def Formula.ValidT (f : Formula Term) : Prop :=
  ∀ (D : Type) (I : Denot D) (F : FInterp D) (g : Assign D),
    f.denote I g (liftAssign F)
```

Up to this point, our notion of logical consequence relates *two* formulas. However, the most common argument has several premises: we say that `C` is a consequence of `P₁, …, Pₙ` when every structure that is a model of all the premises is also a model of $`C`. Just as we did in section {cref "pl"}[], in the next exercise we will define logical consequence from a list of premises to a conclusion.

::::exercise (rating := 2) (name := "ex-fol-implies-from-list")
Just as {name}`PL.Formula.impliesL` did in section {cref "pl"}[], complete the definition below so that we can speak of $`Δ ⊨ α`, the logical consequence of a list of formulas. Use {name}`Formula.ValidT` and {name}`Formula.conjs`.

```lean
def Formula.ImpliesL (hs : List (Formula Term)) (c : Formula Term) : Prop :=
  solution!(Formula.ValidT (.impl (Formula.conjs hs) c))
```
::::

::::exercise (rating := 5) (name := "ex-fol-entails")
Complete the following examples, which involve proving logical consequence from a list of premises involving formulas with terms. The second one does not hold, and to show this it suffices to exhibit a model of the two premises that does not satisfy the conclusion.

```lean
namespace ExEntailsTerms

def R (t u : Term) : Formula Term := .atom "R" [t, u]

def ta : Term := .struct "a" []
def tb : Term := .struct "b" []

def symmR : Formula Term :=
  .forall_ x (.forall_ y (.impl (R tx ty) (R ty tx)))

def intNe : Denot Nat
  | "R", [i, j] => i ≠ j
  | _, _ => False

def fab : FInterp Nat
  | "a", [] => 0
  | "b", [] => 1
  | _, _ => 0

def g : Assign Nat := fun _ => 0

example : Formula.ImpliesL [symmR, R ta tb] (R tb ta) := by
  solution!
   intro D I F g
   simp [Formula.conjs, Formula.denote, symmR, R, liftAssign,
         Assign.update, tx, ty, x, y]
   intro hsym hab
   exact hsym _ _ hab

example : ¬ Formula.ImpliesL [symmR, R ta tb] (R ta ta) := by
  solution!
   intro h
   have h₁ := h Nat intNe fab g
   simp [Formula.conjs, Formula.denote, symmR, R, ta, tb, liftAssign,
         fab, Assign.update, tx, ty, x, y, intNe] at h₁

end ExEntailsTerms
```
::::

```lean
end FOL
```
