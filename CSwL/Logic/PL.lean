import CSwLMeta
import Bib
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import CSwLCompat

open Verso.Genre Manual
open CSwLMeta

set_option verso.code.warnLineLength 100

#doc (Manual) "Propositional Logic" =>
%%%
tag := "pl"
file := "PL"
%%%

```lean
namespace PL
```

# Introduction
%%%
tag := "pl-intro"
%%%

In section {cref "proof"}[], propositional formulas were written directly as terms of type `Prop`, and using tactics we constructed proofs of propositions `α` from a set of hypotheses `Γ`. That is, we showed how to derive `α` from `Γ`, i.e., `Γ ⊢ α`.

In Lean, `Prop` is a type just as any particular proposition is also a type. The variable `h` below can be understood as an identifier for "any proof" of the proposition `p ∧ q`. And Lean adopts the principle of "proof irrelevance", meaning Lean does not distinguish different proofs of a proposition. As a consequence, the `Prop` type is not computable; it is not "data" that can be manipulated. For example, we cannot extract the components of a conjunction `a ∧ b`. Lean knows that all proofs of `a ∧ b` are irrelevant and equal, so it does not allow you to use a proof like any other data of a `Type`. We cannot, for example, pattern match on `h` below.

```lean +error
def doesNotWork (p q : Prop) (h : p ∧ q) : Type :=
  match h with
  | And.intro ha _hb => ha
```

In this section, we want to manipulate formulas and decide when a formula `α` is a logical consequence of `β`, that is, `β ⊨ α`. The notion of logical consequence is semantic. For every possible choice of truth values for the propositional symbols in `α` and `β`, whenever `β` is true, `α` must be true. To _compute_ the truth value of a formula, we will need to manipulate the formula as data, and calculate its truth value from a mapping of propositional variables to truth values.

In a problem with a finite number of propositions, the numbers are usually small enough that a systematic analysis of all combinations of truth values is feasible in practice.


# Syntax of Propositional Logic
%%%
tag := "pl-syntax"
%%%

To construct formulas, we will no longer be able to use Lean's notation available for `Prop`. When we write `p ∧ q`, the symbol `∧` is an infix operator (it appears between the arguments) and represents the {lean}`And.intro` constructor of the {lean}`And` type. Operators, in order to be used in infix form, need a precedence mechanism to allow terms like `p ∧ q ∧ r` to be interpreted as `p ∧ (q ∧ r)` rather than `(p ∧ q) ∧ r`, that is, to always have an unambiguous reading. None of this will be available to us in the syntax we will introduce in this section.

Our formulas will be represented by terms of the inductive type `Formula`. An atom is identified by a name, and the name is a {lean}`String`.

```lean
inductive Formula where
  | atom (name : String)
  | top
  | bot
  | neg (f : Formula)
  | conj (f g : Formula)
  | disj (f g : Formula)
  deriving DecidableEq, Repr
```

The constructors {name}`Formula.top` and {name}`Formula.bot` represent the propositions "always true" and "always false". They are syntactic objects that will always be interpreted as the truth values {lean}`true` and {lean}`false` in the semantics. With this type, we can represent arbitrarily complex formulas.

```lean
#eval
  let p  : Formula := .atom "p"
  let q  : Formula := .atom "q"
  let f₁ : Formula := .neg (.neg p)
  let f₂ : Formula := .disj (.neg p) q
  Formula.conj f₁ f₂
```

Since we do not have infix symbols, we have no ambiguity. The two possible interpretations for the ambiguous sentence "Maria is young and pretty or sad" would be:

```lean
namespace Maria

def j : Formula := .atom "MJ"
def b : Formula := .atom "MB"
def t : Formula := .atom "MT"

def form₁ := Formula.conj j (.disj b t)
def form₂ := Formula.disj (.conj j b) t

end Maria
```

:::dev "Alexandre (rademaker)"
We need to think how to use `Cslib.Logic.PL.Proposition` here instead of the local definitions.
:::

In propositional logic (PL), a *propositional language* is the set of all formulas that can be constructed from a *vocabulary* of non-logical symbols (the atoms represented by {lean}`Formula.atom`). Above, from the atoms constructed with the strings "MJ", "MB", and "MT", infinitely many formulas of arbitrary complexity can be built by combining the remaining constructors of {lean}`Formula`. Each of these constructors represents a logical operator.

We can also think of a given formula (or set of formulas) as inducing a vocabulary, the set of all symbols that occurred in the formula (or set of formulas). In the previous example, `j`, `b`, and `t` are Lean identifiers for terms of type {lean}`Formula`; they represent formulas in PL, but they are not in PL—they are in the metalanguage. The strings "MJ", "MB", and "MT" are the names of the atoms used in the formulas, the vocabulary of these formulas.

The `names` function below extracts the vocabulary of a formula. The resulting list must be sorted and without duplicates.

```lean
def Formula.namesRaw : Formula → List String
  | .atom name => [name]
  | .top => []
  | .bot => []
  | .neg f => f.namesRaw
  | .conj f g => f.namesRaw ++ g.namesRaw
  | .disj f g => f.namesRaw ++ g.namesRaw

def Formula.names (f : Formula) : List String :=
  f.namesRaw.dedup.mergeSort (· ≤ ·)

example : Maria.form₁.names == ["MB", "MJ", "MT"] :=
  by native_decide
```

:::exercise (rating := 1) (name := "collect-atoms")
Complete the definition of the `namesL` function below, which extends the `names` function to a list of formulas. If your definition is correct, the proof of the example should be obtained directly with the {tactic}`native_decide` tactic. Hint: do not repeat sorting.

```lean
def Formula.namesL (fs : List Formula) : List String :=
  solution!(
   fs.foldl (λ acc f => f.namesRaw ++ acc) [] |>.dedup.mergeSort (· ≤ ·))

example : Formula.namesL [Maria.form₁, Maria.form₂] == ["MB", "MJ", "MT"] :=
  solution!(by native_decide)
```
:::

:::exercise (rating := 1) (name := "collect-atoms-alternative")
Complete the definition of the `Formula.names₁` function with an alternative implementation for {lean}`Formula.names` that, instead of removing duplicates and sorting at the end of the recursion, builds the output list sorted and without duplicates. If your definition is correct, the proof of the example should be obtained directly with the {tactic}`native_decide` tactic. Hint: do not repeat sorting.

```lean
def Formula.namesRaw₁ (f : Formula) (sofar : List String) : List String :=
  solution!(
  match f with
  | .atom name => sofar.insertP (· == name) name
  | .top => []
  | .bot => []
  | .neg f => f.namesRaw₁ sofar
  | .conj f g =>
      let as := f.namesRaw₁ sofar
      let bs := g.namesRaw₁ sofar
      as.merge bs
  | .disj f g =>
      let as := f.namesRaw₁ sofar
      let bs := g.namesRaw₁ sofar
      as.merge bs)

def Formula.names₁ (f : Formula) : List String :=
  solution!(f.namesRaw₁ [])

example : Maria.form₁.names₁ == ["MB", "MJ", "MT"] :=
  solution!(by native_decide)
```
:::


Not all connectives need to be defined as "primitives". As we saw in exercise {cref "implication-as-disj"}[], implication can be defined as a disjunction, and double implication (biconditional) as a conjunction of implications.

```lean
def Formula.impl (f g : Formula) : Formula := .disj (.neg f) g

def Formula.iff (f g : Formula) : Formula :=
  .conj (Formula.impl f g) (Formula.impl g f)
```

Conjunction and disjunction are binary. They could take a list of formulas `conj (fs : List Formula)`, but a constructor that stores a `List Formula` inside the type itself makes it a _nested_ inductive type, which is more complicated to manipulate in Lean. However, we can define functions that take lists of formulas and build conjunctions and disjunctions. Below, `top`/`bot` are the base cases of the recursion for `conjs`/`disjs`.

```lean
def Formula.conjs : List Formula → Formula
  | [] => .top
  | [f] => f
  | f :: fs => .conj f (Formula.conjs fs)

def Formula.disjs : List Formula → Formula
  | [] => .bot
  | [f] => f
  | f :: fs => .disj f (Formula.disjs fs)
```

Note that {name}`Formula.bot` is the neutral element of disjunction, `bot ∨ a`, and {name}`Formula.top` is the neutral element of conjunction, `top ∧ a`. An empty conjunction is always true, and an empty disjunction is always false. This suggests the following alternative implementations.

```lean
def Formula.conjs₁ (fs : List Formula) : Formula :=
  fs.foldl .conj .top

def Formula.disjs₁ (fs : List Formula) : Formula :=
  fs.foldl .disj .bot
```

:::exercise (rating := 1) (name := "bangu-form")
Three people are suspected of rooting for Bangu F.C. Aparecido interviewed the three of them to try to find out, and obtained the following statements:

- Auro: Joaquim does not root for BFC and Cláudia roots for BFC.
- Joaquim: If Auro does not root for BFC, Cláudia does not root for BFC either.
- Cláudia: I root for BFC, but at least one of the others does not root for BFC.

Considering that the atomic formulas `A`, `J`, and `C` represent, respectively, that Auro, Joaquim, and Cláudia root for BFC, complete the formalization of the three statements by constructing the corresponding expressions of type {name}`Formula`.


```lean
namespace Bangu

def A : Formula := .atom "Auro"
def J : Formula := .atom "Joaquim"
def C : Formula := .atom "Claudia"

def depo1 : Formula := solution!(.conj (.neg J) C)
def depo2 : Formula := solution!(.impl (.neg A) (.neg C))
def depo3 : Formula := solution!(.conj C (.disj (.neg A) (.neg J)))

end Bangu
```
:::

:::exercise (rating := 1) (name := "exclusive-or")
The expression `p ∨ q` is true even when both `p` and `q` are true. In everyday language, "or" is often exclusive, as in "You can have the ice cream or the cotton candy, but not both." Define a connective `xor` for "exclusive or" using the already defined connectives.

```lean
def Formula.xor (f g : Formula) : Formula :=
  solution!(.disj (.conj f (.neg g)) (.conj (.neg f) g))
```
:::

A term of type {lean}`Formula` is data. None of the exercises below would be possible in `Prop`. There is no way to ask a value of type `Prop` "how many `∧` does this proposition have", because `Prop` does not store the formula that proved it. Let us define the following formulas to use in the next exercises.

```lean
def form1 : Formula :=
  .conj (.atom "p") (.neg (.atom "p"))

def form2 : Formula :=
  .disjs [.atom "p1", .atom "p2", .atom "p3", .atom "p4"]

def form3 : Formula :=
  let p : Formula := .atom "p"
  let q : Formula := .atom "q"
  .iff (.impl p q ) (.disj (.neg p) q)
```

:::exercise (rating := 1) (name := "count-operators")
Implement a function `countOps` to count the number of logical operators in a formula. The {tactic}`decide` tactic is like asking Lean to run the decision procedure for a Boolean proposition and, if the result is true, turn that result into a proof.

```lean
def Formula.countOps : Formula → Nat :=
  solution!(fun
    | .atom _ => 0
    | .top => 0
    | .bot => 0
    | .neg f => 1 + f.countOps
    | .conj f g => 1 + f.countOps + g.countOps
    | .disj f g => 1 + f.countOps + g.countOps)

example : form2.countOps = 3 := solution!(by decide)
```
:::

:::exercise (rating := 1) (name := "formula-depth")
Implement a function `depth` to compute the depth of the parse tree of a formula.

```lean
def Formula.depth : Formula → Nat :=
  solution!(fun
    | .atom _ => 0
    | .top => 0
    | .bot => 0
    | .neg f => 1 + f.depth
    | .conj f g => 1 + max f.depth g.depth
    | .disj f g => 1 + max f.depth g.depth)

example : form2.depth = 3 := solution!(by decide)
```
:::



# Semantics of Propositional Logic
%%%
tag := "pl-semantics"
%%%

All the derivation rules we used in section {cref "proof"}[] are justified by a semantic notion of *logical consequence*. We understand that `P` must be true whenever `P ∧ Q` is true, for any possible translation of `P` and `Q` back into natural language expressions, which is why we accept `P ∧ Q ⊨ P`. To formalize this notion of "all possible translations", we will need a process to evaluate logical formulas to truth values.

From an initial mapping of propositional symbols to Boolean values, the {name}`Bool` type in Lean, we recursively obtain the truth value of any term of type {name}`Formula`. The constructors {name}`Formula.top` and {name}`Formula.bot` are constants; no valuation affects them. We can notice that, of all the cases in the recursion, only the atom case (constructor {name}`Formula.atom`) looks up the passed valuation; the other cases merely combine the truth values of the subformulas.

```lean
/-- The evaluation of a formula `f`, given the function `value`
    that gives each atom its truth value. -/
def Formula.eval (f : Formula) (value : String → Bool) : Bool :=
  match f with
  | .atom name => value name
  | .top => true
  | .bot => false
  | .neg g => !g.eval value
  | .conj g h => g.eval value && h.eval value
  | .disj g h => g.eval value || h.eval value
```

The {name}`Formula.eval` function performs the recursion and takes as a parameter the function that gives the truth value of an atom. All the semantics we build below goes through {name}`Formula.eval`.

We call formulas that are always true for any valuation of their propositional variables *tautologies*, or simply *valid* formulas. If `α` is a tautology, it means `⊨ α`; it does not depend on any hypothesis to be true. Formulas that are always false for every valuation are called *contradictions* (or unsatisfiable). A formula is *satisfiable* if there is at least one valuation that makes it true. A formula is *contingent* if there is at least one valuation that makes the formula true and at least one that makes it false. We can conclude that if `α` is a contradiction, then `⊨ ¬ α` (its negation is valid). Every tautology is satisfiable, but not every satisfiable formula is a tautology.

:::exercise (rating := 1) (name := "valuations")
Construct the valuations `v₁` and `v₂` such that the following examples can be proved with the {tactic}`decide` tactic.

```lean
namespace TestVals

def p : Formula := .atom "p"
def q : Formula := .atom "q"
def r : Formula := .atom "r"

def form1 : Formula := .neg (.disj (.conj p r) (.neg q))
def form2 : Formula := .disj (.impl q p) (.conj r (.neg q))
def form3 : Formula := .impl (.conj q (.neg p)) (.neg r)

def v₁ (v : String) : Bool :=
 solution!(
  match v with
   | "p" => false | "q" => true | "r" => false
   | o   => false
  )

def v₂ (v : String) : Bool :=
 solution!(
  match v with
   | "p" => true | "q" => false | "r" => false
   | o   => false
  )

example : form1.eval v₁ = true  := solution!(by decide)
example : form1.eval v₂ = false := solution!(by decide)
example : form2.eval v₁ = false := solution!(by decide)
example : form3.eval v₂ = true  := solution!(by decide)

end TestVals
```
:::

Next, we define the `allVals` function that generates the list of all possible valuations over the vocabulary of a {name}`Formula`.

```lean
abbrev Valuation := List (String × Bool)

/-- return an evaluation function from `Valuation`. -/
def Valuation.toFun (vs : Valuation) : String → Bool :=
  fun n => (vs.lookup n).getD false

def genVals : List String → List Valuation
  | [] => [[]]
  | n :: ns =>
    let vs := (genVals ns)
    vs.map ((n, true) :: ·) ++ vs.map ((n, false) :: ·)

/-- return all possible valuations for `f`. -/
def Formula.allVals (f : Formula) : List Valuation :=
  genVals f.names
```

With these functions, we can construct the truth table of a formula.

```lean
#eval
 let as := form1.allVals
 List.zip as (as.map (fun vs => form1.eval vs.toFun))
```

To decide whether a formula is a tautology, satisfiable, or a contradiction, we can traverse all possible valuations, which are finite because a formula has finitely many atoms.

```lean
def Formula.tautology (f : Formula) : Bool :=
  f.allVals.all (fun v => f.eval v.toFun)

def Formula.satisfiable (f : Formula) : Bool :=
  f.allVals.any (fun v => f.eval v.toFun)

def Formula.contradiction (f : Formula) : Bool :=
  !f.satisfiable

#eval form1.contradiction
#eval (Formula.neg form1).tautology
#eval form1.satisfiable
```

And as we already know from exercise {cref "implication-as-disj"}[], we can show that {name}`form3` is a tautology.

```lean
#eval form3.tautology
```

:::exercise (rating := 1) (name := "ex-pl-contingent")
Complete the definition of a contingent formula. To prove the example, use {tactic}`native_decide`.

```lean
def Formula.contingent (f : Formula) : Bool :=
  solution!(f.satisfiable && !f.tautology)

example : (Formula.atom "q").satisfiable := by
  solution!(native_decide)
```
:::

:::exercise (rating := 1) (name := "ex-pl-satisfiable")
Complete the definition of `F`, which should only use the atoms `p` and `q`, and prove the example.

```lean
namespace ExSat

def p : Formula := .atom "p"
def q : Formula := .atom "q"

def F : Formula := solution!(.impl p (.impl (.disj q p) p))

example : F.satisfiable ∧ F.depth = 4 := by
  solution!
   constructor
   · native_decide
   · rw [F, Formula.impl]
     decide

end ExSat
```
:::

Next, we write `implies` for the logical consequence relation, calling attention to the relationship between `P ⊨ Q` and `⊨ P → Q`. A proposition `Q` is a logical consequence of `P` if and only if the implication `P → Q` is a tautology. Since `P → Q ≡ ¬ P ∨ Q ≡ ¬ (P ∧ ¬ Q)`, we can also say that `P ⊨ Q` if and only if `⊨ ¬ (P ∧ ¬ Q)`.

We can extend this to a logical consequence of formulas `{P₁, …, Pₙ} ⊨ α`, indicating that every valuation that makes the formulas `P₁, …, Pₙ` true also makes `α` true. This is equivalent to stating that the implication from the conjunction of the premises to the conclusion is valid: `⊨ (P₁ ∧ … ∧ Pₙ) → α`.

Two formulas `α` and `β` are *logically equivalent*, written `α ≡ β`, if they have the same truth value for every possible valuation. It follows from the definition that all tautologies are logically equivalent to each other, and the same holds for contradictions.

```lean
def Formula.implies (f g : Formula) : Bool :=
  (Formula.conj f (.neg g)).contradiction

def Formula.equivalent (f g : Formula) : Bool :=
  f.implies g && g.implies f
```

:::exercise (rating := 1) (name := "ex-pl-equiv")
Complete the examples with formulas that are equivalent to, yet syntactically different from, `F0`, `F1`, and `F2`. All the `example`s can be proved with the {tactic}`native_decide` tactic. Your formulas should only use the already defined atoms `p` and `q`.

```lean
namespace ExEquiv
def p : Formula := .atom "p"
def q : Formula := .atom "q"

def F0 : Formula := .neg (.neg p)
def F1 : Formula := .impl p q
def F2 : Formula := .neg (.iff p q)

example : F0.equivalent solution!(p) :=
 solution!(by native_decide)

example : F1.equivalent solution!(.disj (.neg p) q) :=
 solution!(by native_decide)

example : F2.equivalent
   solution!(.disj (.conj (.neg p) q) (.conj (.neg q) p)) :=
 solution!(by native_decide)
end ExEquiv
```
:::

::::exercise (rating := 2) (name := "implies-from-list")
Our definition {name}`Formula.implies` relates two formulas. Complete the definition below so that we can speak of `Γ ⊨ α`, the logical consequence of a list of formulas.

```lean
def Formula.impliesL (hs : List Formula) (c : Formula) : Bool :=
  solution!((Formula.conjs hs).implies c)
```
::::

::::exercise (rating := 2) (name := "pl-consequence")
Formalize the logical consequences below by completing the code as new examples using terms of type {name}`Formula`. The first two have already been formalized.

1. `p ⊨ p ∨ q`
2. `p, q ⊨ ¬ p`
3. `p → q ⊨ ¬p → ¬q`
4. `¬q ⊨ p→q`
5. `¬p, q→p ⊨ ¬q`

In all cases, to close the proofs, you only need the {tactic}`native_decide` tactic. Note that when logical consequence holds, the {lean}`Bool` type can be coerced to `Prop` automatically by Lean, so you do not need to write `P.implies Q = true`, just `P.implies Q`. However, when we want to show that the consequence does not hold, we need `P.implies Q = false`.

```lean
namespace Cons

def p : Formula := .atom "p"
def q : Formula := .atom "q"

example : p.implies (.disj p q) :=
  by native_decide

-- SOLUTION
example : Formula.impliesL [p,q] (.neg p) = false :=
  by native_decide

example : (Formula.impl p q).implies (.impl (.neg p) (.neg q)) = false :=
  by native_decide

example : (Formula.neg q).implies (.impl p q) = false :=
  by native_decide

example
  : Formula.impliesL [.neg p, .impl q p] (.neg q) = true :=
  by native_decide
-- END SOLUTION

end Cons
```
::::

:::exercise (rating := 1) (name := "bangu-proof")
Complete the definition of `banguSolution` so that the formula represents the solution to the Bangu F.C. supporters problem assuming that all 3 statements were true. The proof of the example is completed with {tactic}`native_decide`.

```lean
namespace Bangu

def banguSolution : Formula := solution!(.conjs [A, (.neg J), C])

example : Formula.impliesL [depo1, depo2, depo3] banguSolution = true :=
  solution!(by native_decide)

end Bangu
```
:::


The semantics of propositional logic can also be given in the form of updates on valuations. First fix a set of valuations as the current state and then define an update function that keeps only the valuations that satisfy a given formula.

```lean
def update (vals : List Valuation) (f : Formula) : List Valuation :=
  vals.filter (fun v => f.eval v.toFun)
```

Updating the state of all valuations with a contradiction leaves nothing; updating with a tautology removes nothing. Updating with a contingent formula removes something, and updating with its negation removes the complement.

```lean
#eval form1.allVals
#eval (update form1.allVals form1)
#eval (update form1.allVals (.neg form1))
#eval (update form2.allVals (.neg form2))
```


# Translation of `Formula` into `Prop`
%%%
tag := "pl-to-prop"
%%%

Given the definitions of the syntax and semantics of `PL`, we can prove some meta-theorems about them. In the following chapters, these results will not necessarily be used, but they show that our definitions are consistent. The following theorems are at the level of the Lean language, meaning they are not theorems in the `PL` language, but about the `PL` language. Below we prove two theorems. The theorem `top_equiv_taut` states that every tautology is equivalent to {name}`Formula.top`. The theorem `neg_taut_is_contradiction` states that if a formula is a tautology, its negation is a contradiction.

```lean
namespace MetaTheorems
open Formula

theorem top_equiv_taut (f : Formula) : f.tautology ↔ f.equivalent top := by
  have hv : (conj top (neg f)).allVals = f.allVals := rfl
  simp only [equivalent, implies,
   contradiction, satisfiable, tautology, hv, eval]
  simp [List.all_eq_true]

theorem neg_taut_is_contradiction (f : Formula) :
  f.tautology ↔ (Formula.neg f).contradiction := by
  have hv : (neg f).allVals = f.allVals := rfl
  simp only [contradiction, satisfiable, tautology, eval, hv]
  simp [List.all_eq_true]
```

And we can also prove the contraposition principle. We have that `F₁ ⊨ F₂` if and only if `¬ F₂ ⊨ ¬F₁`. Expanding the definition of {name}`Formula.implies` and {name}`Formula.satisfiable`, we get the statement of theorem `contraposition_principle₁`. Its proof is direct, corresponding to evaluating the definition of {name}`Formula.eval` followed by applying the commutativity of Boolean conjunction. However, it is not the principle directly.

```lean
theorem contraposition_principle₁ (F₁ F₂ : Formula) (v : Valuation) :
    (conj F₁ (neg F₂)).eval v.toFun =
    (conj (neg F₂) (neg (neg F₁))).eval v.toFun := by
  simp [Formula.eval]
  exact Bool.and_comm _ _
```

Theorem `contraposition_principle₂`, on the other hand, corresponds exactly to the statement of the principle. However, to prove it, we need a few additional steps. First, we need to prove that all possible valuations for `F₁` coincide with those of `F₂`; this is our hypothesis `hv`. We also need to show that if two lists are permutations of each other, then sorting them will produce the same list; this is the auxiliary theorem `mergeSort_eq_of_perm`. The notation `List.perm_append_comm.dedup` corresponds to a composition of proofs; Lean resolves it to the composition of {name}`List.Perm.dedup` with {name}`List.perm_append_comm`. As the reader can imagine, these auxiliary results combined with some other additional theorems would be sufficient for better automation of the proof of `contraposition_principle₂` and other even more relevant theorems about `PL`. However, our goal is only to illustrate Lean's ability to prove these results. Finally, we suggest that the reader consult {citep Bib.LLR}[] or navigate through the definitions in their editor if they wish to understand all the theorems and tactics used in the following proofs.

```lean
theorem mergeSort_eq_of_perm {xs ys : List String}
    (h : xs.Perm ys)
    : xs.mergeSort (· ≤ ·) = ys.mergeSort (· ≤ ·) :=
    ((List.mergeSort_perm xs _).trans
     (h.trans (List.mergeSort_perm ys _).symm)).eq_of_pairwise'
    (List.pairwise_mergeSort' _ _) (List.pairwise_mergeSort' _ _)

theorem contraposition_principle₂ (F₁ F₂ : Formula) :
    F₁.implies F₂ ↔ (Formula.neg F₂).implies (.neg F₁) := by
  have hv :
    (conj F₁ (neg F₂)).allVals = (conj (neg F₂) (neg (neg F₁))).allVals := by
    simp [Formula.allVals, Formula.names, Formula.namesRaw]
    exact congrArg genVals
      (mergeSort_eq_of_perm List.perm_append_comm.dedup)
  simp only [Formula.implies, Formula.contradiction,
    Formula.satisfiable, hv, Formula.eval]
  constructor
  all_goals
  · intro h
    simpa [Bool.and_comm, Bool.not_not] using h

end MetaTheorems
```

Finally, the mapping from {lean}`Formula` into `Prop` can be defined as a function that interprets each formula as the proposition it asserts, given a mapping of atoms into `Bool`.

```lean
def Formula.denote (f : Formula) (v : String → Bool) : Prop :=
  match f with
  | .atom name => v name
  | .top => True
  | .bot => False
  | .neg g => ¬ g.denote v
  | .conj g h => g.denote v ∧ h.denote v
  | .disj g h => g.denote v ∨ h.denote v
```

Notice what each case does: it replaces a constructor of {lean}`Formula` with the corresponding connective of `Prop`. The data's {lean}`Formula.conj` becomes the proposition's `∧`, and {name}`Formula.neg` becomes `¬`. The theorem that closes the chapter says that the two readings agree: given a valuation, computing the truth value of a formula results in `true` if and only if the proposition resulting from the formula for the same valuation has a proof.

```lean
open Formula in

theorem Formula.eval_iff_denote (f : Formula) (v : String → Bool) :
    f.eval v = true ↔ f.denote v := by
  induction f with
  | atom name => simp [eval, denote]
  | top => simp [eval, eval, denote]
  | bot => simp [eval, eval, denote]
  | neg g ih =>
      simp only [eval, eval, denote] at ih ⊢
      rw [← ih]
      simp
  | conj g h ihg ihh =>
      simp only [eval, eval, denote] at ihg ihh ⊢
      simp [ihg, ihh]
  | disj g h ihg ihh =>
      simp only [eval, eval, denote] at ihg ihh ⊢
      simp [ihg, ihh]
```

```lean
end PL
```
