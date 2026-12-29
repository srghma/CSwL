import CSwLMeta
import Bib
import Mathlib.Tactic.Use
import CSwL.Logic.FOL
import CSwLCompat

open Verso.Genre Manual
open CSwLMeta

set_option verso.code.warnLineLength 100

#doc (Manual) "Second-Order Logic" =>
%%%
tag := "sol"
file := "SOL"
%%%

```lean
namespace SOL
```

# Introduction
%%%
tag := "sol-intro"
%%%

In first-order logic (FOL), quantifiers range exclusively over *individuals* of a domain $`D`: we can write `∀ x, P x` or `∃ y, R x y`, where `x` and `y` stand for elements of $`D`. The predicate and function symbols (`P`, `R`, `f`), however, are fixed by the structure's interpretation and cannot be quantified over.

Many natural mathematical and logical statements require us to quantify over *properties* or *relations* themselves, rather than just individuals:

* **Leibniz's Law (Identity of Indiscernibles)**: two objects are equal if and only if they share all the same properties:
  `∀ x y, (∀ P, P x ↔ P y) → x = y`.
* **Mathematical Induction**: a property that holds for `0` and is preserved by the successor operation holds for every natural number:
  `∀ P, P 0 → (∀ n, P n → P (n + 1)) → ∀ n, P n`.
* **Graph Colorability**: a graph is 2-colorable if there *exist* two predicates (sets of vertices) `R` and `B` that partition the vertices such that no edge connects two vertices of the same color.
* **Transitive Closure and Finiteness**: properties of graphs such as connectivity or finiteness of the domain cannot be expressed by any single first-order formula.

*Second-order logic* (SOL) extends first-order logic by allowing quantifiers (`∀` and `∃`) over *predicate variables* (and, in full generality, *function variables*). When quantification is restricted to unary predicates (subsets of the domain), the system is called *monadic second-order logic* (MSO). When predicates of arbitrary arity are allowed, we speak of *full* (or *polyadic*) second-order logic.


# Second-Order Logic in {lean}`Prop`
%%%
tag := "sol-prop"
%%%

Before building a syntactic representation of second-order logic as data, it is worth noticing that Lean's own type theory—specifically, the {lean}`Prop` universe—already supports second-order (and higher-order) quantification directly. In Lean, a predicate over a type `U` is simply a function `P : U → Prop`, and we can quantify over `P` using `∀` and `∃`.

For example, Leibniz's principle of the identity of indiscernibles and the principle of mathematical induction are both valid propositions in Lean:

```lean
theorem leibniz_eq {U : Type} (x y : U) :
    (∀ P : U → Prop, P x ↔ P y) → x = y := by
  intro h
  exact (h (fun z => x = z)).mp rfl

example :
    ∀ P : Nat → Prop, P 0 → (∀ n, P n → P (n + 1)) → ∀ n, P n := by
  intro P h0 hs n
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih
```

Notice how `leibniz_eq` is proved: we instantiate the universally quantified predicate `P` with the specific property `fun z => x = z` ("being equal to `x`"). Since `x = x` holds by `rfl`, `P y` must also hold, yielding `x = y`.

In impredicative type theories like Lean's `Prop`, even the propositional connectives can be encoded using second-order quantification over propositions (`P : Prop`). For instance, `False` can be defined as `∀ P : Prop, P`, and conjunction `A ∧ B` as `∀ P : Prop, (A → B → P) → P`.

::::exercise (rating := 2) (name := "ex-sol-impredicative")
Prove the following equivalences using second-order quantification over {lean}`Prop`.

```lean
example (A B : Prop) :
    (A ∧ B) ↔ (∀ P : Prop, (A → B → P) → P) := by
  solution!
    constructor
    · intro ⟨ha, hb⟩ P h
      exact h ha hb
    · intro h
      exact ⟨h A (fun ha _ => ha), h B (fun _ hb => hb)⟩

example (A B : Prop) :
    (A ∨ B) ↔ (∀ P : Prop, (A → P) → (B → P) → P) := by
  solution!
    constructor
    · intro hab P ha hb
      cases hab with
      | inl a => exact ha a
      | inr b => exact hb b
    · intro h
      exact h (A ∨ B) Or.inl Or.inr
```
::::


# Syntax of SOL
%%%
tag := "sol-syntax"
%%%

To analyze second-order formulas as data—computing their free variables or evaluating them over finite structures—we define an inductive type `Formula` inside `namespace SOL`.

We distinguish two kinds of variables:
* Individual variables `Variable` (for elements of the domain), and
* Predicate variables `PredVar`, each carrying a name and an arity.

```lean
structure Variable where
  name : String
  index : List Nat
  deriving DecidableEq, Repr

structure PredVar where
  name : String
  arity : Nat
  deriving DecidableEq, Repr

def Variable.toText : Variable → String
  | ⟨name, []⟩ => name
  | ⟨name, [i]⟩ => s!"{name}{i}"
  | ⟨name, is⟩ =>
    name ++ String.intercalate "_" (is.map toString)

instance : ToString Variable := ⟨Variable.toText⟩
instance : ToString PredVar := ⟨fun p => p.name⟩

def x : Variable := ⟨"x", []⟩
def y : Variable := ⟨"y", []⟩
def z : Variable := ⟨"z", []⟩

def P₁ : PredVar := ⟨"P", 1⟩
def R₂ : PredVar := ⟨"R", 2⟩
```

Now we define `Formula`. In addition to fixed predicate symbols (`atom`) and equality (`eq`), we include predicate variable application (`papp`) and second-order quantifiers (`forallP` and `existsP`).

```lean
inductive Formula where
  | atom (name : String) (args : List Variable)
  | papp (p : PredVar) (args : List Variable)
  | eq (t1 t2 : Variable)
  | top
  | bot
  | neg (f : Formula)
  | impl (f1 f2 : Formula)
  | equi (f1 f2 : Formula)
  | conj (f1 f2 : Formula)
  | disj (f1 f2 : Formula)
  | forall_ (v : Variable) (f : Formula)
  | exists_ (v : Variable) (f : Formula)
  | forallP (p : PredVar) (f : Formula)
  | existsP (p : PredVar) (f : Formula)
  deriving Repr
```

We also define a `ToString` instance to display second-order formulas in a readable format.

```lean
def Formula.toText : Formula → String
  | .atom name [] => name
  | .atom name args =>
    name ++ "[" ++ String.intercalate ", " (args.map toString) ++ "]"
  | .papp p [] => p.name
  | .papp p args =>
    p.name ++ "[" ++ String.intercalate ", " (args.map toString) ++ "]"
  | .eq t1 t2 => s!"{t1} = {t2}"
  | .neg f => s!"~{f.toText}"
  | .impl f1 f2 => s!"({f1.toText} ==> {f2.toText})"
  | .equi f1 f2 => s!"({f1.toText} <=> {f2.toText})"
  | .top => "⊤"
  | .bot => "⊥"
  | .conj f1 f2 => s!"({f1.toText} & {f2.toText})"
  | .disj f1 f2 => s!"({f1.toText} | {f2.toText})"
  | .forall_ v f => s!"∀{v} {f.toText}"
  | .exists_ v f => s!"∃{v} {f.toText}"
  | .forallP p f => s!"∀{p} {f.toText}"
  | .existsP p f => s!"∃{p} {f.toText}"

instance : ToString Formula := ⟨Formula.toText⟩
```

With `Formula`, we can formalize Leibniz's principle and graph 2-colorability as data:

```lean
def leibnizFormula : Formula :=
  .forall_ x (.forall_ y
    (.impl (.forallP P₁ (.equi (.papp P₁ [x]) (.papp P₁ [y])))
           (.eq x y)))

def twoColorable : Formula :=
  let R : PredVar := ⟨"R", 1⟩
  let B : PredVar := ⟨"B", 1⟩
  let E (u v : Variable) : Formula := .atom "E" [u, v]
  .existsP R (.existsP B
    (.conj
      (.forall_ x (.conj (.disj (.papp R [x]) (.papp B [x]))
                         (.neg (.conj (.papp R [x]) (.papp B [x])))))
      (.forall_ x (.forall_ y
        (.impl (E x y)
               (.neg (.disj (.conj (.papp R [x]) (.papp R [y]))
                            (.conj (.papp B [x]) (.papp B [y])))))))))
```

::::exercise (rating := 1) (name := "ex-sol-translate")
Using `Formula`, formalize the following second-order statements:

1. `hasSubrelation`: there exists a binary relation `R₂` that is a subrelation of `E` (`∀ x y, R[x,y] → E[x,y]`) and is non-empty (`∃ x y, R[x,y]`).
2. `allReflexive`: every reflexive binary relation `R₂` satisfies `∀ x, ∃ y, R[x, y]`.

```lean
def hasSubrelation : Formula :=
  solution!(
    .existsP R₂
      (.conj
        (.forall_ x (.forall_ y (.impl (.papp R₂ [x, y]) (.atom "E" [x, y]))))
        (.exists_ x (.exists_ y (.papp R₂ [x, y])))))

def allReflexive : Formula :=
  solution!(
    .forallP R₂
      (.impl
        (.forall_ x (.papp R₂ [x, x]))
        (.forall_ x (.exists_ y (.papp R₂ [x, y])))))
```
::::

Just as individual quantifiers bind individual variables, second-order quantifiers bind predicate variables. In `∀P F` or `∃P F`, the quantifier binds every free occurrence of `P` in `F`.

::::exercise (rating := 1) (name := "ex-sol-free-pred-vars")
Implement `Formula.freePredVars`, which returns the list of all free predicate variables in a formula (preserving duplicates or removing them—the example below uses `eraseDups`).

```lean
def Formula.freePredVars : Formula → List PredVar :=
  solution!(fun
    | .atom _ _ => []
    | .papp p _ => [p]
    | .eq _ _ => []
    | .top => []
    | .bot => []
    | .neg f => f.freePredVars
    | .impl f1 f2 => f1.freePredVars ++ f2.freePredVars
    | .equi f1 f2 => f1.freePredVars ++ f2.freePredVars
    | .conj f1 f2 => f1.freePredVars ++ f2.freePredVars
    | .disj f1 f2 => f1.freePredVars ++ f2.freePredVars
    | .forall_ _ f => f.freePredVars
    | .exists_ _ f => f.freePredVars
    | .forallP p f => f.freePredVars.filter (· != p)
    | .existsP p f => f.freePredVars.filter (· != p))

example :
    (leibnizFormula.freePredVars.eraseDups) = [] :=
  solution!(by native_decide)

example :
    ((Formula.papp R₂ [x, y]).freePredVars.eraseDups) = [R₂] :=
  solution!(by native_decide)
```
::::


# Semantics of SOL
%%%
tag := "sol-semantics"
%%%

To interpret a second-order formula in a structure $`\mathcal A = (D, I)`, we need two assignments:
* An *individual assignment* `g : Variable → D`, mapping individual variables to elements of $`D`.
* A *predicate assignment* `pg : PredVar → List D → Bool` (or `List D → Prop`), mapping each predicate variable of arity $`n` to an $`n`-ary relation on $`D`.

In **standard (full) semantics**, a second-order quantifier `∀P` ranges over *all* relations of the appropriate arity on $`D`—that is, over the full power set $`\mathcal{P}(D^n)`. Under standard semantics, second-order logic is remarkably expressive: for example, Peano's axioms become *categorical* (any two models of second-order Peano Arithmetic are isomorphic to $`\mathbb{N}`). However, this expressiveness comes at a steep meta-theoretic cost: by Gödel's incompleteness theorem, standard SOL has no sound and complete effective proof system, and both the Compactness theorem and the Löwenheim–Skolem theorem fail.

An alternative is **Henkin semantics** (general models), where `∀P` ranges over a designated collection $`\mathcal{D}_n \subseteq \mathcal{P}(D^n)` of admissible relations rather than the entire power set. Under Henkin semantics, completeness, compactness, and Löwenheim–Skolem are restored, at the cost of allowing non-standard models.

Over a *finite* domain `dom : List D`, the power set $`\mathcal{P}(D^n)` is itself finite, so we can enumerate all possible relations of arity $`n` and evaluate second-order formulas computationally. Let us define individual assignments, predicate assignments, and relation enumeration.

```lean
def Assign (D : Type) := Variable → D

def Assign.update {D : Type}
    (g : Assign D) (v : Variable) (d : D) : Assign D :=
  fun w => if w = v then d else g w

def PAssign (D : Type) := PredVar → List D → Bool

def PAssign.update {D : Type}
    (pg : PAssign D) (p : PredVar) (r : List D → Bool) : PAssign D :=
  fun q => if q = p then r else pg q

abbrev Interp (D : Type) := String → List D → Bool
```

To enumerate all $`n`-ary Boolean relations over `dom : List D`, we first generate all `n`-tuples of elements of `dom`, and then generate all Boolean functions over that list of tuples:

```lean
def tuples {D : Type} (dom : List D) : Nat → List (List D)
  | 0 => [[]]
  | n + 1 => (dom.map fun d => (tuples dom n).map (d :: ·)).flatten

def allBoolFuns {α : Type} [DecidableEq α] : List α → List (α → Bool)
  | [] => [fun _ => false]
  | t :: ts =>
    let fs := allBoolFuns ts
    fs.map (fun f xs => if xs == t then true else f xs) ++
    fs.map (fun f xs => if xs == t then false else f xs)

def allRels {D : Type} [DecidableEq D]
    (dom : List D) (arity : Nat) : List (List D → Bool) :=
  allBoolFuns (tuples dom arity)
```

Now we can define `Formula.eval` for SOL. Notice how `forallP` and `existsP` use `allRels dom p.arity` together with `List.all` and `List.any`:

```lean
def Formula.eval {D : Type} [DecidableEq D]
    (f : Formula) (dom : List D) (I : Interp D)
    (g : Assign D) (pg : PAssign D) : Bool :=
  match f with
  | .atom name args => I name (args.map g)
  | .papp p args => pg p (args.map g)
  | .eq t1 t2 => g t1 == g t2
  | .top => true
  | .bot => false
  | .neg f => !(f.eval dom I g pg)
  | .impl f1 f2 => !(f1.eval dom I g pg) || f2.eval dom I g pg
  | .equi f1 f2 => f1.eval dom I g pg == f2.eval dom I g pg
  | .conj f1 f2 => f1.eval dom I g pg && f2.eval dom I g pg
  | .disj f1 f2 => f1.eval dom I g pg || f2.eval dom I g pg
  | .forall_ v f => dom.all fun d => f.eval dom I (g.update v d) pg
  | .exists_ v f => dom.any fun d => f.eval dom I (g.update v d) pg
  | .forallP p f =>
    (allRels dom p.arity).all fun r => f.eval dom I g (pg.update p r)
  | .existsP p f =>
    (allRels dom p.arity).any fun r => f.eval dom I g (pg.update p r)
```

Let us test `twoColorable` on two small graphs with 3 vertices (`Fin 3`): a path `0 — 1 — 2` (which is 2-colorable) and a triangle `0 — 1 — 2 — 0` (which is not 2-colorable). Because `dom` has 3 vertices and `R`, `B` are unary predicates, there are only $`2^3 = 8`$ candidate relations for each color, so `native_decide` checks all combinations instantaneously.

```lean
def dom3 : List (Fin 3) := [0, 1, 2]

def pathInterp : Interp (Fin 3)
  | "E", [0, 1] | "E", [1, 0] => true
  | "E", [1, 2] | "E", [2, 1] => true
  | _, _ => false

def triangleInterp : Interp (Fin 3)
  | "E", [0, 1] | "E", [1, 0] => true
  | "E", [1, 2] | "E", [2, 1] => true
  | "E", [2, 0] | "E", [0, 2] => true
  | _, _ => false

def g03 : Assign (Fin 3) := fun _ => 0
def pg03 : PAssign (Fin 3) := fun _ _ => false

example : twoColorable.eval dom3 pathInterp g03 pg03 = true := by
  native_decide

example : twoColorable.eval dom3 triangleInterp g03 pg03 = false := by
  native_decide
```

::::exercise (rating := 2) (name := "ex-sol-eval")
Verify that `leibnizFormula` and `allReflexive` evaluate to `true` on `dom3` (with `pathInterp`), using {tactic}`native_decide`. Note that for `allReflexive`, `R₂` has arity 2 over 3 elements ($`2^9 = 512`$ relations), which is still fast enough for `native_decide`. On the other hand, test `hasSubrelation` on an empty graph `emptyInterp` (where no edges exist) and show it evaluates to `false`.

```lean
def emptyInterp : Interp (Fin 3) := fun _ _ => false

example : leibnizFormula.eval dom3 pathInterp g03 pg03 = true :=
  solution!(by native_decide)

example : allReflexive.eval dom3 pathInterp g03 pg03 = true :=
  solution!(by native_decide)

example : hasSubrelation.eval dom3 emptyInterp g03 pg03 = false :=
  solution!(by native_decide)
```
::::


# Translation of `Formula` into `Prop`
%%%
tag := "sol-to-prop"
%%%

Just as we did for propositional and first-order logic, we can define `Formula.denote` to translate any second-order `Formula` into a Lean `Prop`, capturing standard full semantics over any domain type `D` (finite or infinite).

```lean
abbrev Denot (D : Type) := String → List D → Prop
def PDenot (D : Type) := PredVar → List D → Prop

def PDenot.update {D : Type}
    (pg : PDenot D) (p : PredVar) (r : List D → Prop) : PDenot D :=
  fun q => if q = p then r else pg q

def Formula.denote {D : Type}
    (f : Formula) (I : Denot D)
    (g : Assign D) (pg : PDenot D) : Prop :=
  match f with
  | .atom name args => I name (args.map g)
  | .papp p args => pg p (args.map g)
  | .eq t1 t2 => g t1 = g t2
  | .top => True
  | .bot => False
  | .neg f => ¬ f.denote I g pg
  | .impl f1 f2 => f1.denote I g pg → f2.denote I g pg
  | .equi f1 f2 => f1.denote I g pg ↔ f2.denote I g pg
  | .conj f1 f2 => f1.denote I g pg ∧ f2.denote I g pg
  | .disj f1 f2 => f1.denote I g pg ∨ f2.denote I g pg
  | .forall_ v f => ∀ d : D, f.denote I (g.update v d) pg
  | .exists_ v f => ∃ d : D, f.denote I (g.update v d) pg
  | .forallP p f => ∀ r : List D → Prop, f.denote I g (pg.update p r)
  | .existsP p f => ∃ r : List D → Prop, f.denote I g (pg.update p r)
```

Using `Formula.denote`, we define validity and logical consequence for SOL in `Prop`:

```lean
def Formula.Valid (f : Formula) : Prop :=
  ∀ (D : Type) (I : Denot D) (g : Assign D) (pg : PDenot D),
    f.denote I g pg

def Formula.Implies (f g : Formula) : Prop :=
  (Formula.impl f g).Valid
```

We can now prove that `leibnizFormula` is valid in *every* structure, over *every* domain `D`—not just finite ones:

```lean
theorem leibnizFormula_valid : leibnizFormula.Valid := by
  intro D I g pg
  simp only [leibnizFormula, Formula.denote, Assign.update, PDenot.update]
  intro a b h
  have h' := (h (fun xs => xs = [a]))
  simp_all only [↓reduceIte, x, y, Variable.mk.injEq, String.reduceEq, and_true]
  grind only [= List.map_cons, = List.map_nil, Assign.update, #c37c, #4790]
```

::::exercise (rating := 3) (name := "ex-sol-valid")
Prove that `allReflexive` is valid in every structure.

```lean
theorem allReflexive_valid : allReflexive.Valid := by
  solution!
    intro D I g pg
    simp only [allReflexive, Formula.denote, PDenot.update]
    intro r hrefl a
    solve_by_elim
```
::::

```lean
end SOL
```
