import CSwLMeta
import Bib
import Mathlib.Tactic
import CSwL.IntroL
import CSwLCompat

open Verso.Genre Manual
open CSwLMeta

set_option verso.code.warnLineLength 100

#doc (Manual) "Proofs in Lean" =>
%%%
tag := "proof"
file := "Proof"
%%%

In this chapter, we will talk about the `Prop` type in Lean for representing logical propositions in dependent types. The representation of propositions and the construction of proofs is what makes Lean a proof assistant, in addition to a programming language. We will present proofs as terms and the construction of proofs with tactics.

We assume familiarity with propositional and predicate logic — syntax, semantics, and the notion of consequence. For an introduction from the beginning, see {citep Bib.enderton2001}[].

```lean
namespace Proof
```

# The {lean}`Prop` Type and Proofs
%%%
tag := "proof-prop"
%%%

What differentiates Lean from other languages like Python or Java is the ability to use the same language to program functions and write proofs about these functions.

A proposition is a statement that can be true or false. The statement `1 = 1` is true, while `square₁ 12 = 2` is false. Every proposition is a type in `Prop` {citep Bib.FAA2025}[]. We can declare propositions, but we cannot _evaluate_ a proposition. Note that asking for its type is not the same as deciding whether it is true.

```lean
def p₁ : Prop := 1 = 1
def p₂ : Prop := 1 = 2
#check p₁
#check p₂

open IntroL in
#check square₁ 12 = 2
```

In Lean, propositions are types and proofs are terms of those types. That is, proving something is the exact same act as constructing a value in `Prop`. Therefore, the most direct way to prove something is to write the term by hand, just as we define any function. Proving `1 = 1` is exhibiting a term of type `1 = 1`, which is exactly what the {name}`refl` constructor of the {lean}`Eq` type does below. This type represents the equality relation. We can note that declaring a theorem is very similar to declaring a function, as we saw in chapter {cref "lean"}[].

```lean
theorem OneEqSelf : 1 = 1 := Eq.refl 1
```

However, for slightly less trivial properties, the term to prove a proposition can become large and unnatural to write manually. That is where the word `by` comes in. It introduces a _mode_ called 'tactic mode' where we use a small language of commands (tactics) in which we describe how the proof should be assembled and let Lean build the term for us.

The {tactic}`rfl` tactic proves equalities when both sides are equal by definition, that is, when Lean can reduce them to the same expression by computation. This reduction includes, for example, unfolding definitions, function application, and `let` evaluation. This is an important consequence of Lean's foundation in the _Calculus of Inductive Constructions_ (CIC) {citep Bib.nederpelt2014}[]: type expressions and programs can be computed and compared by reduction. Thus, `rfl` is often used to say that both sides are equal because they are the same value after reducing the code. The `#print double_theorem` command will show that the {tactic}`rfl` tactic constructed the term {name}`Eq.refl`.

```lean
def double (n : Nat) := n + n

theorem double_theorem : double 5 = 5 + 5 := by rfl
```

The {tactic}`rfl` tactic only works when both sides are identical by definition. For properties that require algebraic laws (such as the commutativity of multiplication), we need to apply specific theorems, such as {name}`Nat.mul_comm`.

```lean
example (z : Nat) : (λ x ↦ 2 * x) z = (fun y => 2 * y) z := by
  rfl

example (z : Nat) : (λ x ↦ 2 * x) z = (fun y => y * 2) z := by
  exact Nat.mul_comm 2 z
```

::::exercise (rating := 1) (name := "rfl-arithmetic")

Complete the proof below using the {tactic}`rfl` tactic. This is the first proof of the [Natural Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4/). The reader is invited to play NNG for a good introduction to proofs in Lean.

```lean
example (x q : Nat) : 37 * x + q = 37 * x + q :=
 solution!(rfl)
```
::::

# Propositional Logic in Lean
%%%
tag := "proof-pl"
%%%

```lean
namespace PL
```

The logical connectives `∧`, `∨`, `→`, `↔`, and `¬` are available directly in Lean, so a propositional formula can be represented as a proposition in Lean. This provides us with a convenient bridge between natural language semantics and formal reasoning. We can translate the semantic content of a sentence into a proposition in Lean and then use Lean to verify whether a conclusion follows from a set of hypotheses.

::::exercise (rating := 1) (name := "prop-exchange")
If the exchange rate falls, we have inflation. If exports grow, we reduce the deficit. The exchange rate falls or we reduce the deficit. Therefore, we have inflation or exports grow.

Complete the definition `exchange` to formalize the previous paragraph. You should use the declared propositional variables for `p` (exchange rate falls), `q` (we have inflation), `r` (exports grow), and `s` (we reduce the deficit) to construct the expected proposition.

```lean
namespace Exchange

variable (p q r s : Prop)

def exchange : Prop :=
  solution!(
   ((p → q) ∧ (r → s) ∧ (p ∨ s)) → (q ∨ r)
  )

end Exchange
```

The more observant reader will note that the argument in the paragraph is invalid. But its negation does not hold in general either. That is, the formula we obtained above is true in some cases and false in others.
::::

We call a set of deduction rules a "deductive system". There are several deductive systems. The formalization of `Prop` in Lean corresponds to the implementation of the system called *natural deduction* defined by Gerhard Gentzen in 1930. Using the rules of natural deduction, we can prove that a formula `α` can be derived from a set of formulas `Γ`, written `Γ ⊢ α`. We say `⊢ α` when the formula `α` is valid, a tautology.

In this deductive system, each connective comes with two types of rules: *introduction* rules, which tell us how to construct a proof whose conclusion uses the connective, and *elimination* rules, which tell us how to use a proof whose hypothesis uses it.

```lean
variable {P Q R : Prop}
```

The introduction rule for `→` states that to prove `P → Q`, we assume `P` and derive `Q`. The `intro` tactic moves the antecedent into the hypotheses.

The elimination rule is the so-called *modus ponens* rule. From `P → Q` and `P`, we can conclude `Q`. The Lean term `h hP` is already a proof of `Q`. The `apply` tactic does the same thing backwards; it transforms the goal `Q` into the new goal `P`. {tactic}`exact` closes the proof by providing the hypothesis whose type matches the goal's type. {tactic}`assumption` automatically searches whether any hypothesis in the context matches the goal, without needing to name it explicitly.

```lean
example : P → (Q → P) := by
  intro hP hQ
  exact hP

example (h₁ : P → Q) (h₂ : Q → R) : P → R := by
  intro hP
  apply h₂
  apply h₁
  assumption

example (h : P → Q) (hP : P) : Q := h hP
```

For conjunction, proving `P ∧ Q` depends on a proof of `P` and a proof of `Q`. The {tactic}`constructor` tactic splits the goal into two new goals; the anonymous constructor `⟨_, _⟩` does the same in term form. The elimination of `∧` in `P ∧ Q` means that we can conclude `P` or `Q`. There are two rules, and in Lean they are the projections `.1` (or `.left`) and `.2` (or `.right`). The `obtain` tactic destructures the hypothesis at once, naming both parts.


```lean
example (hP : P) (hQ : Q) : P ∧ Q := by
  constructor
  · exact hP
  · exact hQ

example (hP : P) (hQ : Q) : P ∧ Q := ⟨hP, hQ⟩
example (hP : P) (hQ : Q) : P ∧ Q := And.intro hP hQ

example (h : P ∧ Q) : Q ∧ P := by
  obtain ⟨hP, hQ⟩ := h
  exact ⟨hQ, hP⟩

example (h : P ∧ Q) : Q ∧ P := ⟨h.2, h.1⟩
```

Disjunction `∨` is *inclusive*: `P ∨ Q` is also true when both `P` and `Q` are true. To prove `P ∨ Q`, it suffices to prove one of the two sides. There are two rules, and the constructors {name}`Or.inl` (applied by the {tactic}`left` tactic) and {name}`Or.inr` (applied by the {tactic}`right` tactic) formalize them. The elimination rule for disjunction is the theorem {name}`Or.elim`, the so-called "proof by cases". Given the hypothesis `P ∨ Q`, we do not know which of the two propositions is true. Therefore, to conclude `R`, we need to prove `R` in both cases (assuming `P` in the first and `Q` in the second). The {tactic}`cases` tactic generates exactly these two scenarios.

```lean
example (hP : P) : P ∨ Q := by
  left
  exact hP

example (h : P ∨ Q) : Q ∨ P := by
  cases h with
  | inl hP => right; exact hP
  | inr hQ => left; exact hQ
```

There is no primitive connective for negation: `¬ P` is notation for `P → False`, where `False` is the proposition that has no proof. Thus, negation introduction uses the same rule as implication introduction `→`. To prove `¬P`, we assume `P` to derive `False`. Elimination is the elimination of `→`. The rule traditionally called *ex falso quodlibet* (principle of explosion)—from a contradiction or a false premise, any conclusion can be deduced—is `False.elim` in Lean. Both together are `absurd`.

```lean
example (h : P → Q) : ¬Q → ¬P := by
  intro hnQ hP
  exact hnQ (h hP)

example (hP : P) (hn : ¬P) : False := hn hP
example (h : False) : P := False.elim h
example (hP : P) (hn : ¬P) : Q := absurd hP hn
```

The biconditional `P ↔ Q` is defined as the conjunction of the two implications `((P → Q) ∧ (Q → P))`; the {tactic}`constructor` tactic invokes {name}`Iff.intro`, which transforms the proof goal into two proofs, one for each implication. The constructor parameters explain the elimination rules, two rules since it is a conjunction of implications: {name}`Iff.mpr` and {name}`Iff.mp`.

```lean
example : P ∧ Q ↔ Q ∧ P := by
  constructor
  · intro h; exact ⟨h.2, h.1⟩
  · intro h; exact ⟨h.2, h.1⟩

example (h : P ↔ Q) (hP : P) : Q := h.mp hP
```

Up to this point, all the rules we have used belong to *constructive* (or intuitionistic) logic. In it, proving a disjunction `P ∨ Q` requires explicitly constructing a proof of `P` or a proof of `Q`. It is not permitted to claim that "one of the two is true" without knowing which one. In particular, constructive logic does not assume that every proposition is necessarily true or false. *Classical logic* adds the law of excluded middle, {name}`Classical.em`, which states that for any proposition `P`, `P ∨ ¬P` holds. From this principle, we derive two fundamental tactics for classical proofs:

- {tactic}`by_cases`. When we use `by_cases (hP : P)`, the current goal is split into two independent cases, one assuming `hP : P` (`P` is true) and the other assuming `hP : ¬P` (`P` is false).
- {tactic}`by_contra`: Performs a proof by contradiction (reductio ad absurdum). To prove `P`, we assume `¬ P` and the goal becomes deriving a contradiction (`False`).

```lean
example : P ∨ ¬P := Classical.em P

example : ¬¬P → P := by
  intro h
  by_cases hP : P
  · exact hP
  · exact absurd hP h

example (h : ¬¬P) : P := by
  by_contra hn
  exact h hn
```

::::exercise (rating := 2) (name := "de-morgan")
One of De Morgan's laws holds constructively; the other requires the law of excluded middle.

```lean
example : ¬(P ∨ Q) ↔ (¬P ∧ ¬Q) := solution!(by
  constructor
  · intro h
    exact ⟨fun hP => h (Or.inl hP), fun hQ => h (Or.inr hQ)⟩
  · intro h hor
    cases hor with
    | inl hP => exact h.1 hP
    | inr hQ => exact h.2 hQ)

example : ¬(P ∧ Q) ↔ (¬P ∨ ¬Q) := solution!(by
  constructor
  · intro h
    by_cases hP : P
    · right; intro hQ; exact h ⟨hP, hQ⟩
    · left; exact hP
  · intro h hand
    cases h with
    | inl hnP => exact hnP hand.1
    | inr hnQ => exact hnQ hand.2)
```
::::


::::exercise (rating := 1) (name := "contrapositive")
Prove the contrapositive. Only one of the directions requires classical reasoning.

```lean
example : (P → Q) ↔ (¬Q → ¬P) := solution!(by
  constructor
  · intro h hnQ hP
    exact hnQ (h hP)
  · intro h hP
    by_contra hnQ
    exact h hnQ hP)
```
::::


::::exercise (rating := 2) (name := "implication-as-disj")
Complete the proof below. Note that this proof requires the classical fragment. Try using {tactic}`by_cases`.

```lean
example (P Q : Prop) : (P → Q) → ¬ P ∨ Q := by
  solution!
    intro h
    by_cases hP : P
    · right
      exact h hP
    · left
      exact hP
```
::::


::::exercise (rating := 1) (name := "and-comm")
Prove that conjunction is commutative.

```lean
example (P Q : Prop) : P ∧ Q ↔ Q ∧ P := by
 solution!
   constructor
   · intro h
     obtain ⟨h1, h2⟩ := h
     apply And.intro
     · exact h2
     · exact h1
   · intro h
     constructor
     · exact h.2
     · exact h.1
```
::::

::::exercise (rating := 1) (name := "implication-transitivity")
Complete the proof below.

```lean
example (P Q R : Prop) (h : P → Q) (h2 : Q → R) : P → R := by
  solution!
    intro hp
    apply h2
    apply h
    exact hp
```
::::

::::exercise (rating := 1) (name := "unfold-direct-proof")
In some proofs, we may need to unfold a definition before any other step of manipulating logical connectives. Right after introducing the antecedent of the implication as a hypothesis, consider `unfold E at h` to unfold the definition of `E` in the newly introduced hypothesis `h`. Close the proof with the {tactic}`linarith` tactic.

```lean
def E (x y : Nat) : Prop := x = y

example (x : Nat) : E x 1 → x ≠ 2 := by
  solution!
    intro h
    unfold E at h
    linarith
```
::::

::::exercise (rating := 1) (name := "unfold-rw-conjunction")
In the proof below, the antecedent of the implication needs to be turned into a hypothesis, say `h`. Then we can unfold the definition of `E`. At this point, {tactic}`linarith` would already close the proof. However, we suggest a more manual solution: obtain two new hypotheses `h1` and `h2` from `h` (conjunction elimination). From there, we can rewrite the _goal_ with hypotheses of the form `h : α = β` using `rewrite [h]`, which will rewrite the _goal_ by replacing occurrences of `α` with `β`. Finally, we close the proof with {tactic}`rfl`. Also try the variation of `rewrite` called `rw`, which attempts to apply {tactic}`rfl` right after the rewrites.

```lean
example (x y : Nat) : E x 0 ∧ E y 0 → x = y := by
  solution!
    intro h
    unfold E at h
    obtain ⟨h1, h2⟩ := h
    rewrite [h1,h2]
    rfl
```
::::


::::exercise (rating := 2) (name := "dresses")
Three sisters — Ana, Maria, and Cláudia — went to a party wearing dresses of different colors. One wore blue, another white, and the third black. Arriving at the party, the host asked who each of them was.

- The one in blue answered: "Ana is the one wearing white";
- The one in white said: "I am Maria";
- The one in black answered: "Cláudia is the one wearing white".

The host was able to identify each sister considering that:

- Ana always tells the truth;
- Maria sometimes tells the truth;
- Cláudia never tells the truth.

To begin, let us introduce variables of type `Prop`, each representing a proposition. There are 3 people and 3 colors. We will represent "Ana wears blue" by `Aa`, and so on.

```lean
namespace Dresses

variable (Aa Ab Ap Ma Mb Mp Ca Cb Cp  : Prop)
```

The idea is that the conditions of the problem are translated into propositional formulas. For example, we can formalize the sentence "Ana wears blue, white, or black" as {lean}`Aa ∨ Ab ∨ Ap`. Note that the formula was not obtained directly from the original linguistic construction, a clause coordinating its constituents in the predicate. Intuitively, the sentence was instead interpreted as three coordinated clauses: "Ana wears blue or Ana wears white or Ana wears black".

The complete formalization of the problem must take into account not only what was said explicitly, but also some implicitly assumed conditions. First, that each sister wears one of the colors.

```lean
variable (hA : Aa ∨ Ab ∨ Ap)
variable (hM : Ma ∨ Mb ∨ Mp)
variable (hC : Ca ∨ Cb ∨ Cp)
```

Next, that each dress belongs to one of the sisters.

```lean
variable (ha : Ma ∨ Aa ∨ Ca)
variable (hb : Ab ∨ Mb ∨ Cb)
variable (hp : Ap ∨ Mp ∨ Cp)
```

We will also need to formalize that each sister wears only one dress and that each dress is worn by only one sister.

```lean
variable (hA1 : (Aa → ¬ Ab ∧ ¬ Ap) ∧ (Ab → ¬ Aa ∧ ¬ Ap) ∧ (Ap → ¬ Aa ∧ ¬ Ab))
variable (hM1 : (Ma → ¬ Mb ∧ ¬ Mp) ∧ (Mb → ¬ Ma ∧ ¬ Mp) ∧ (Mp → ¬ Ma ∧ ¬ Mb))
variable (hC1 : (Ca → ¬ Cb ∧ ¬ Cp) ∧ (Cb → ¬ Ca ∧ ¬ Cp) ∧ (Cp → ¬ Ca ∧ ¬ Cb))

variable (ha1 : (Ma → ¬ Aa ∧ ¬ Ca) ∧ (Ca → ¬ Aa ∧ ¬ Ma) ∧ (Aa → ¬ Ma ∧ ¬ Ca))
variable (hb1 : (Mb → ¬ Ab ∧ ¬ Cb) ∧ (Cb → ¬ Ab ∧ ¬ Mb) ∧ (Ab → ¬ Mb ∧ ¬ Cb))
variable (hp1 : (Mp → ¬ Ap ∧ ¬ Cp) ∧ (Cp → ¬ Ap ∧ ¬ Mp) ∧ (Ap → ¬ Mp ∧ ¬ Cp))
```

Finally, from the questions asked to the sisters, we can extract the following propositions. From the first question, we extract `h1` and `h2`. From the second question, we extract `h3`, and from the third question, `h4` and `h5`. The reader can check how these propositions were extracted by considering each possible sister answering each question.

```lean
variable (h1 : Aa → Ab)
variable (h2 : Ca → ¬ Ab)

variable (h3 : ¬ Ab)

variable (h4 : Ap → Cb)
variable (h5 : Cp → ¬ Cb)
```

Complete the proof of the theorem, proving that the dresses problem has the solution where Ana wears black, Cláudia wears white, and Maria wears blue. The `include ... in` declaration will include the previously declared variables (the hypotheses) that are actually needed as parameters for the following theorem. Including unnecessary hypotheses will emit a warning, but not an error.

```lean
include hA ha hC1 h1 h3 h4 in

theorem vestidos : Ap ∧ Cb ∧ Ma := by

  have hnAa : ¬ Aa := by
    solution!
      intro hAa
      exact h3 (h1 hAa)

  have hAp : Ap := by
   cases hA with
   | inl hAa => exact absurd hAa hnAa
   | inr hx =>
     solution!
      cases hx with
      | inl hAb => exact absurd hAb h3
      | inr hAp => exact hAp

  have hCb : Cb := by
    solution!
      exact h4 hAp

  have hnCa : ¬ Ca :=  by
    solution!
     exact (hC1.2.1 hCb).1

  have hMa : Ma := by
    solution!
     rcases ha with hMa | hAa | hCa
     · exact hMa
     · exact absurd hAa hnAa
     · exact absurd hCa hnCa

  exact ⟨hAp, hCb, hMa⟩

end Dresses
```
::::


```lean
end PL
```

# Quantifier Rules in Lean
%%%
tag := "proof-quantifiers"
%%%

The {lean}`Prop` type is not limited to propositional reasoning; it also allows us to represent propositions of first-order logic. As we saw, Lean is founded on type theory, in which every variable belongs to some type. We can understand a type as the "universe" or "domain of discourse" of formal logic. However, as we will see, there is an important difference: while classical first-order logic requires the domain of interpretation to always be a non-empty set, in Lean a type does not necessarily have to be inhabited.

The expressiveness of {lean}`Prop` goes beyond first-order logic. We could also speak of [many-sorted](https://en.wikipedia.org/wiki/First-order_logic) logics where we could have more than one type used in the same logical expression. For example, we might want to use first-order logic for geometry, with quantifiers over points and lines. However, in this section, we restrict predicates to a single universe `U`.

```lean
section FOL

variable (U : Type)
variable (P Q : U → Prop)
```

Following the structure of the previous section, we will explain four new rules: two for the universal quantifier (`∀`) and two for the existential quantifier (`∃`).

The introduction of `∀` establishes that, to prove that a property holds for all `x`, it suffices to take an arbitrary `x` and demonstrate that the property applies to it. In tactic mode, we use the same {tactic}`intro` tactic, but now it adds a new object to the context, also as a variable of the appropriate type, instead of a hypothesis of type {lean}`Prop`. The elimination of `∀` is done by direct application: if we have a proof `h : ∀ x, P x` and an object `d`, the application `h d` gives us a proof of `P d`, provided the types are compatible.

```lean
example (h : ∀ x, P x) : ∀ y, P y := by
  intro n
  exact h n
```

The introduction of `∃` requires a witness (the object that satisfies the property). In tactic mode, the {tactic}`use` tactic replaces the quantified variable with the provided object and leaves as a new goal the proof that such object satisfies the predicate. In term mode, this is done by the {name}`Exists.intro` constructor.

```lean
example (y : U) (h : P y) : ∃ x, P x :=
  Exists.intro y h

example (y : U) (h : P y) : ∃ x, P x := by
  use y
```

The elimination of `∃` is the most delicate rule. From `∃ x, P x` we know that there is a witness, but we do not know which element of the domain to use. The {tactic}`obtain` tactic applies the theorem {name}`Exists.elim`, introducing the witness with a name in the context, along with the property it satisfies.

```lean
example (h : ∃ x, P x ∧ Q x) : ∃ x, Q x := by
  apply Exists.elim h
  intro d hd
  use d
  exact hd.2

example (h : ∃ x, P x ∧ Q x) : ∃ x, Q x := by
  obtain ⟨d, hP, hQ⟩ := h
  exact ⟨d, hQ⟩
```

Having presented the introduction and elimination rules for quantifiers, it is important to observe how Lean treats the existence of values in a type in practice.

The proof below of `(∀ x, P x) → ∃ x, P x` is only valid if we previously declare a variable `u : U`. This highlights a subtle difference between traditional first-order logic and its implementation in Lean: while classical natural deduction implicitly assumes that the universe of discourse is always non-empty, in Lean a type can be empty (uninhabited). Thus, to instantiate the witness with `use u`, we need to provide the explicit assumption that there exists at least one element `u : U`. Another way to achieve the same effect would be to require that the type `U` implements the {name}`Nonempty` class.

```lean
variable (u : U)

example: (∀ x , P x) → ∃ x, P x := by
 intro h
 use u
 exact h u
```

::::exercise (rating := 2) (name := "forall-exists-swap")
Prove the example below and reflect on why we cannot replace `→` with `↔`.

```lean
example {U : Type} (R : U → U → Prop) :
  (∃ y, ∀ x, R x y) → (∀ x, ∃ y, R x y) := by
 solution!
  intro h
  obtain ⟨d, hd⟩ := h
  intro x
  exact ⟨d, hd x⟩
```
::::

::::exercise (rating := 1) (name := "exists-witness")
Prove that `∃ n : Nat, n + n = 10`, exhibiting the witness. You can use {name}`Exists.intro`.

```lean
example : ∃ n : Nat, n + n = 10 := by
  solution!
    apply Exists.intro 5
    rfl
```
::::

```lean
end FOL
```


# Invalid Arguments and Counterexamples
%%%
tag := "proof-counterexamples"
%%%

Consider the argument: "if it rains, the street gets wet. The street is wet. Therefore, it rained."

With `p` for "it rains" and `q` for "the street gets wet", we can formalize it as we did in exercise {cref "prop-exchange"}[].

```lean
namespace WetStreet

variable (p q : Prop)

def wetStreet : Prop := ((p → q) ∧ q) → p

#check wetStreet
```

Since `p` and `q` were declared with `variable`, the definition `wetStreet` does not refer to a fixed proposition. Lean adds these variables as arguments to the definition, as `#check` shows. That is why we need to write `wetStreet p q` to obtain a proposition; only after receiving both propositions does it become a proposition. In the following `example`s, within the same `namespace`, `p` and `q` are also arguments, so proving `¬ wetStreet p q` means proving `∀ p q, ¬ wetStreet p q`. This is impossible: if `p` is true, the conclusion holds and the entire implication is true. After {tactic}`unfold` and {tactic}`intro`, we are left with the hypothesis `h` and the goal `False`, and nothing in the context allows us to proceed.

```lean +error
example : ¬ wetStreet p q := by
  unfold wetStreet
  intro h
  -- we can't finish it
```

On the other hand, `¬ ∀ p q, wetStreet p q` states that `wetStreet` is *not* true for all choices of `p` and `q`. To prove it, it suffices to exhibit a single choice that makes the premises true and the conclusion false, a counterexample: it does not rain (`p` is `False`) and yet the street is wet (`q` is `True`). The proposition `True` is the one that always holds, and its proof is `True.intro`. In the proof below, `apply h False True` reduces the goal `False` to the task of proving the premises for this choice.

```lean
example : ¬ ∀ p q, wetStreet p q := by
 intro h
 unfold wetStreet at h
 apply h False True
 constructor
 · intro hp ; exact True.intro
 · trivial

end WetStreet
```

The {tactic}`trivial` tactic tries to close the goal using a few other tactics and simple theorems. `True.intro` is in the set of theorems used. A formula like `wetStreet`, which is true for some choices of variables and false for others, is called _contingent_. The same holds for the formula `exchange` from exercise `prop-exchange`.


# Proofs by Induction
%%%
tag := "proof-induction"
%%%

One of the fundamental tools in Lean is the {tactic}`induction` tactic. Instead of proving a property for individual elements, it allows demonstrating that a statement holds for all values of an inductive type (such as `Nat`).

Consider the example below of a proof by induction. First, we demonstrate the property for the case where `n` is the term {name}`Nat.zero`. Next, we prove the inductive step, when `n` is a term generated by the constructor {name}`Nat.succ`, where we assume that the property holds for an `a` (stored in the induction hypothesis `ih`) and demonstrate that it holds for its successor `a + 1`.

```lean
example (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ a ih =>
    linarith
```

# Function Extensionality
%%%
tag := "proof-funext"
%%%

A function can be understood from two perspectives. From the extensional perspective, a function is seen as a relation or mapping table — the set of all input-output pairs, such as the table `{(0, 32), (100, 212), ...}`. From the intensional perspective, a function is the algorithm or instruction itself that computes the output from the input, such as the expression {lean}`λ x ↦ x * 9 / 5 + 32`, a "recipe" that generates the table without needing to enumerate it.

In Lean, the `def` command always defines functions in the intensional sense. However, two intensionally distinct definitions can represent the same function in the extensional sense, as long as they produce the same output for every input. This is the principle of function extensionality: the {tactic}`funext` tactic transforms the goal of proving that two functions are equal (`f = g`) into the goal of demonstrating that they agree at every point of the domain on which they are defined.

```lean
def double₁ (x : Nat) := 2 * x
def double₂ (x : Nat) := x + x

example : double₁ = double₂ := by
  funext n
  rw [double₁, double₂]
  exact (Nat.two_mul n)
```

# Other Tactics
%%%
tag := "proof-tactics"
%%%

In Lean, the {tactic}`decide` and {tactic}`native_decide` tactics share the same basic idea. They are used to prove a proposition by computation, provided there is a {name}`Decidable` instance. However, they execute this computation in different ways. {tactic}`decide` executes inside Lean's own kernel. It is simple and entirely based on reducing terms to Lean's normal forms, but it can be slow for large computations. {tactic}`native_decide` makes the same decision, but compiles the computation to native code before executing it.

```lean
example : (List.range 100000).length = 100000 := by
  native_decide
```

The {tactic}`simp` tactic (short for _simplify_) repeatedly rewrites the _goal_ using a collection of equalities and equivalences already proved in the library, called _simp lemmas_, such as `n + 0 = n`, `xs ++ [] = xs`, or `(p ∧ p) ↔ p`. It continues rewriting as long as some lemma applies and, if the _goal_ reduces to something trivially true, the proof is closed. In square brackets, we can add other facts to the collection: hypotheses from the context or names of definitions, which are then unfolded just as {tactic}`unfold` would do. The variant `simp only [...]` uses *only* the listed facts, which makes the step more predictable. Just like `unfold E at h`, the form `simp at h` simplifies the hypothesis `h` instead of the _goal_; if `h` reduces to `False`, the proof finishes.

```lean
example (xs : List Nat) : (xs ++ []).length + 0 = xs.length := by
  simp

example (n : Nat) : double₁ n = 2 * n := by
  simp only [double₁]

example (p q : Prop) (hp : p) : p ∧ (q → q) := by
  simp [hp]

example (n : Nat) (h : n + 0 ≠ n) : False := by
  simp at h
```

Since {tactic}`simp` hides which lemmas it used, it is better to reserve it for routine steps and write out by hand the steps that matter for the argument. Other tactics, such as {tactic}`omega`, will appear at specific points in the following chapters and will be explained as needed.


```lean
end Proof
```
