import CSwLMeta
import Bib
import Mathlib.Tactic.Use
import CSwL.Logic.SOL
import CSwLCompat

open Verso.Genre Manual
open CSwLMeta

set_option verso.code.warnLineLength 100

#doc (Manual) "Higher-Order Logic" =>
%%%
tag := "hol"
file := "HOL"
%%%

```lean
namespace HOL
```

# Introduction
%%%
tag := "hol-intro"
%%%

In first-order logic (FOL), quantifiers range over individuals of a domain $`D`. In second-order logic (SOL), we extended quantification to properties and relations over $`D`. Yet many concepts in mathematics and computer science go one step further and quantify over *functions and predicates of arbitrary order*:

* **Third-order properties**: a topological space is a collection of subsets $`\mathcal{T} \subseteq \mathcal{P}(D)` (a predicate of type `(D → Prop) → Prop`) closed under arbitrary unions and finite intersections.
* **Higher-order operators**: a closure operator maps predicates to predicates, having type `(D → Prop) → (D → Prop)`, and we may want to quantify over all such operators.
* **Impredicative definitions**: the transitive closure of a binary relation `R` can be defined as the intersection of all transitive relations containing `R`.

*Higher-order logic* (HOL)—most famously formulated as Alonzo Church's *Simple Type Theory* (STT) in 1940—unifies individuals, propositions, predicates, and functions into a single typed framework. Starting from base types for individuals (`ι`) and propositions (`o`), we form function types `α → β` at any finite level. In this setting, a unary predicate on individuals has type `ι → o`, a binary relation has type `ι → ι → o`, and a property of unary predicates has type `(ι → o) → o`.

Why are *types* essential in higher-order logic? Without types, allowing a predicate to be applied to itself leads immediately to **Russell's Paradox**. If we could define `R P := ¬ P P`, then asking whether `R R` holds yields the contradiction `R R ↔ ¬ R R`. Simple types stratify the universe so that a function of type `α → β` can only be applied to an argument of type `α`. Since `α` is strictly smaller than `α → β`, self-application `P P` is ill-typed and rejected syntactically.

Lean's own logic—the *Calculus of Inductive Constructions*—is a dependently typed higher-order logic that extends Church's simple type theory with dependent function types (`Π`-types) and inductive definitions.


# Higher-Order Logic in {lean}`Prop`
%%%
tag := "hol-prop"
%%%

Because Lean's {lean}`Prop` is already a higher-order logic, we can express and prove classic higher-order theorems directly in Lean.

A foundational example is **Cantor's Theorem**: for any type `U`, there is no surjective function from `U` to the type of predicates `U → Prop` (the power set of `U`). In other words, `U → Prop` is strictly larger than `U`. Notice how the proof uses a diagonalization argument reminiscent of Russell's paradox, but now completely well-typed:

```lean
theorem cantor {U : Type} (f : U → (U → Prop)) :
    ∃ S : U → Prop, ∀ x : U, f x ≠ S := by
  refine ⟨fun x => ¬ f x x, ?_⟩
  intro x h
  have hxx : (f x x) ↔ ¬ (f x x) := by
    have := congrFun h x
    exact iff_of_eq this
  exact iff_not_self hxx
```

Another classic higher-order construction is the **transitive closure** of a binary relation `R : U → U → Prop`, defined impredicatively as the intersection of all transitive relations that contain `R`:

```lean
def transClosure {U : Type} (R : U → U → Prop) (x y : U) : Prop :=
  ∀ T : U → U → Prop,
    (∀ a b, R a b → T a b) →
    (∀ a b c, T a b → T b c → T a c) →
    T x y
```

Even without an inductive definition, we can prove that `transClosure R` contains `R` and is itself transitive:

```lean
theorem transClosure_base {U : Type} {R : U → U → Prop} {x y : U}
    (h : R x y) : transClosure R x y := by
  intro T hR _
  exact hR x y h

theorem transClosure_trans {U : Type} {R : U → U → Prop} {x y z : U}
    (hxy : transClosure R x y) (hyz : transClosure R y z) :
    transClosure R x z := by
  intro T hR hT
  exact hT x y z (hxy T hR hT) (hyz T hR hT)
```

::::exercise (rating := 2) (name := "ex-hol-prop")
Prove that `transClosure R` is the *smallest* transitive relation containing `R`: if `T` is any transitive relation containing `R`, then `transClosure R x y → T x y`. Also prove that if `R` is already transitive, then `transClosure R x y → R x y`.

```lean
theorem transClosure_least {U : Type} {R T : U → U → Prop}
    (hR : ∀ a b, R a b → T a b)
    (hT : ∀ a b c, T a b → T b c → T a c)
    {x y : U} : transClosure R x y → T x y := by
  solution!
    intro h
    exact h T hR hT

theorem transClosure_idempotent {U : Type} {R : U → U → Prop}
    (hT : ∀ a b c, R a b → R b c → R a c)
    {x y : U} : transClosure R x y → R x y := by
  solution!
    intro h
    exact h R (fun _ _ hab => hab) hT
```
::::


# Syntax of HOL: Simple Type Theory
%%%
tag := "hol-syntax"
%%%

We now formalize Church's Simple Type Theory as data inside `namespace HOL`. First, we define the simple types `Ty`:
* `ind` represents the base type of individuals (`ι`);
* `prop` represents the type of propositions (`o`);
* `arr α β` represents the function type `α → β`.

```lean
inductive Ty where
  | ind
  | prop
  | arr (dom cod : Ty)
  deriving DecidableEq, Repr

def Ty.toText : Ty → String
  | .ind => "ι"
  | .prop => "o"
  | .arr a b => s!"({a.toText} → {b.toText})"

instance : ToString Ty := ⟨Ty.toText⟩
```

In HOL, there is no separate syntactic category for formulas: *formulas are simply terms of type `Ty.prop`*. We define `Term` with variables, constants, function application (`app`), λ-abstraction (`lam`), equality (`eq`), logical connectives (`impl`, `conj`, `neg`), and typed universal quantification (`forall_`):

```lean
inductive Term where
  | var (name : String) (ty : Ty)
  | const (name : String) (ty : Ty)
  | app (f arg : Term)
  | lam (name : String) (ty : Ty) (body : Term)
  | eq (t1 t2 : Term)
  | impl (f1 f2 : Term)
  | conj (f1 f2 : Term)
  | neg (f : Term)
  | forall_ (name : String) (ty : Ty) (body : Term)
  deriving DecidableEq, Repr
```

Because `Term` is an untyped (extrinsic) syntax tree, we can write ill-typed terms such as self-application. The type-checking function `Term.typeOf` computes `some τ` when a term is well-typed of type `τ`, and `none` otherwise:

```lean
def Term.typeOf : Term → Option Ty
  | .var _ ty => some ty
  | .const _ ty => some ty
  | .app f arg =>
    match f.typeOf, arg.typeOf with
    | some (.arr α β), some α' => if α == α' then some β else none
    | _, _ => none
  | .lam _ ty body => body.typeOf.map (.arr ty ·)
  | .eq t1 t2 =>
    match t1.typeOf, t2.typeOf with
    | some α, some β => if α == β then some .prop else none
    | _, _ => none
  | .impl f1 f2 =>
    match f1.typeOf, f2.typeOf with
    | some .prop, some .prop => some .prop
    | _, _ => none
  | .conj f1 f2 =>
    match f1.typeOf, f2.typeOf with
    | some .prop, some .prop => some .prop
    | _, _ => none
  | .neg f =>
    match f.typeOf with
    | some .prop => some .prop
    | _ => none
  | .forall_ _ _ body =>
    match body.typeOf with
    | some .prop => some .prop
    | _ => none
```

Let us check that a self-application term `P P` is rejected by `Term.typeOf`, whereas a well-typed third-order formula `∃ Φ : (ι → o) → o, ∀ P : ι → o, Φ P` (expressed using `¬ ∀ Φ, ¬ ...`) has type `some .prop`:

```lean
def selfApp : Term :=
  let P := Term.var "P" (.arr .ind .prop)
  .app P P

example : selfApp.typeOf = none := by rfl

def predTy : Ty := .arr .ind .prop
def thirdOrderTy : Ty := .arr predTy .prop

def existsUniversalModal : Term :=
  .neg (.forall_ "Φ" thirdOrderTy
    (.neg (.forall_ "P" predTy
      (.app (.var "Φ" thirdOrderTy) (.var "P" predTy)))))

example : existsUniversalModal.typeOf = some .prop := by rfl
```

::::exercise (rating := 1) (name := "ex-hol-typecheck")
Define a well-typed HOL term `leibnizHOL` representing Leibniz's principle for individuals:
`∀ x : ι, ∀ y : ι, (∀ P : ι → o, (P x → P y) ∧ (P y → P x)) → x = y`.
Verify with {tactic}`rfl` that its inferred type is `some .prop`.

```lean
def leibnizHOL : Term :=
  solution!(
    let x := Term.var "x" .ind
    let y := Term.var "y" .ind
    let P := Term.var "P" predTy
    .forall_ "x" .ind (.forall_ "y" .ind
      (.impl
        (.forall_ "P" predTy
          (.conj (.impl (.app P x) (.app P y))
                 (.impl (.app P y) (.app P x))))
        (.eq x y))))

example : leibnizHOL.typeOf = some .prop :=
  solution!(by rfl)
```
::::


# Semantics of HOL
%%%
tag := "hol-semantics"
%%%

To give a computable semantics to `Term` over a finite base domain `D`, we map each simple type `τ : Ty` to a Lean type `τ.bdenote D`:
* `Ty.ind` denotes `D`;
* `Ty.prop` denotes `Bool`;
* `Ty.arr α β` denotes the function space `α.bdenote D → β.bdenote D`.

```lean
abbrev Ty.bdenote (D : Type) : Ty → Type
  | .ind => D
  | .prop => Bool
  | .arr α β => α.bdenote D → β.bdenote D

def Ty.default {D : Type} (d0 : D) : (τ : Ty) → τ.bdenote D
  | .ind => d0
  | .prop => false
  | .arr _ β => fun _ => β.default d0
```

When `dom : List D` is finite and inhabited (with a default element `d0 : D`), *every* simple type `τ : Ty` has a finite domain of values `enumTy dom d0 τ` and a decidable equality `beqTy dom d0 τ`, defined by mutual recursion on `τ`:

```lean
def allFuns {A B : Type} (defaultB : B) (eqA : A → A → Bool)
    (bs : List B) : List A → List (A → B)
  | [] => [fun _ => defaultB]
  | a :: as =>
    let fs := allFuns defaultB eqA bs as
    (bs.map fun b => fs.map fun f x => if eqA x a then b else f x).flatten

mutual
def beqTy {D : Type} [DecidableEq D] (dom : List D) (d0 : D) :
    (τ : Ty) → τ.bdenote D → τ.bdenote D → Bool
  | .ind, a, b => a == b
  | .prop, a, b => a == b
  | .arr α β, f, g =>
    (enumTy dom d0 α).all fun a => beqTy dom d0 β (f a) (g a)

def enumTy {D : Type} [DecidableEq D] (dom : List D) (d0 : D) :
    (τ : Ty) → List (τ.bdenote D)
  | .ind => dom
  | .prop => [true, false]
  | .arr α β =>
    allFuns (β.default d0) (beqTy dom d0 α) (enumTy dom d0 β) (enumTy dom d0 α)
end
```

An environment `Env D` assigns a value of type `τ.bdenote D` to every `(name, τ)` pair. Using `Term.eval`, any well-typed term evaluates to `some ⟨τ, val⟩` where `val : τ.bdenote D`:

```lean
def Env (D : Type) := (name : String) → (τ : Ty) → τ.bdenote D

def Env.update {D : Type} (env : Env D)
    (name : String) (τ : Ty) (v : τ.bdenote D) : Env D :=
  fun n τ' =>
    if _ : n = name then
      if h : τ = τ' then h ▸ v else env n τ'
    else env n τ'

def Term.eval {D : Type} [DecidableEq D]
    (dom : List D) (d0 : D) (env : Env D) :
    (t : Term) → Option ((τ : Ty) × τ.bdenote D)
  | .var name ty => some ⟨ty, env name ty⟩
  | .const name ty => some ⟨ty, env name ty⟩
  | .app f arg =>
    match f.eval dom d0 env, arg.eval dom d0 env with
    | some ⟨.arr α β, fv⟩, some ⟨α', av⟩ =>
      if h : α = α' then some ⟨β, fv (h ▸ av)⟩ else none
    | _, _ => none
  | .lam name ty body =>
    match body.typeOf with
    | some β =>
      some ⟨.arr ty β, fun x =>
        match body.eval dom d0 (env.update name ty x) with
        | some ⟨β', v⟩ => if h : β' = β then h ▸ v else β.default d0
        | none => β.default d0⟩
    | none => none
  | .eq t1 t2 =>
    match t1.eval dom d0 env, t2.eval dom d0 env with
    | some ⟨α, v1⟩, some ⟨β, v2⟩ =>
      if h : α = β then some ⟨.prop, beqTy dom d0 α v1 (h ▸ v2)⟩ else none
    | _, _ => none
  | .impl f1 f2 =>
    match f1.eval dom d0 env, f2.eval dom d0 env with
    | some ⟨.prop, b1⟩, some ⟨.prop, b2⟩ => some ⟨.prop, !b1 || b2⟩
    | _, _ => none
  | .conj f1 f2 =>
    match f1.eval dom d0 env, f2.eval dom d0 env with
    | some ⟨.prop, b1⟩, some ⟨.prop, b2⟩ => some ⟨.prop, b1 && b2⟩
    | _, _ => none
  | .neg f =>
    match f.eval dom d0 env with
    | some ⟨.prop, b⟩ => some ⟨.prop, !b⟩
    | _ => none
  | .forall_ name ty body =>
    match body.typeOf with
    | some .prop =>
      let res := (enumTy dom d0 ty).all fun x =>
        match body.eval dom d0 (env.update name ty x) with
        | some ⟨.prop, b⟩ => b
        | _ => false
      some ⟨.prop, res⟩
    | _ => none
```

We can now evaluate third-order formulas over `Fin 2` using {tactic}`native_decide`! For `dom2 = [0, 1]`, `predTy` has $`2^2 = 4`$ functions, and `thirdOrderTy` has $`2^4 = 16`$ functions.

```lean
def dom2 : List (Fin 2) := [0, 1]
def env0 : Env (Fin 2) := fun _ τ => τ.default 0

def evalBool {D : Type} [DecidableEq D]
    (dom : List D) (d0 : D) (env : Env D) (t : Term) : Bool :=
  match t.eval dom d0 env with
  | some ⟨.prop, b⟩ => b
  | _ => false

example : evalBool dom2 0 env0 existsUniversalModal = true := by
  native_decide
```

::::exercise (rating := 2) (name := "ex-hol-eval")
Evaluate `leibnizHOL` on `dom2` using {tactic}`native_decide`. Also show that `selfApp` evaluates to `none` under `Term.eval`.

```lean
example : evalBool dom2 0 env0 leibnizHOL = true :=
  solution!(by native_decide)

example : (selfApp.eval dom2 0 env0).isNone = true :=
  solution!(by native_decide)
```
::::


# Translation into {lean}`Prop`
%%%
tag := "hol-to-prop"
%%%

Finally, we can map simple types and terms directly into Lean's `Prop` universe, obtaining standard semantics over an arbitrary (possibly infinite) domain `D : Type`:

```lean
def Ty.pdenote (D : Type) : Ty → Type
  | .ind => D
  | .prop => Prop
  | .arr α β => α.pdenote D → β.pdenote D

def PEnv (D : Type) := (name : String) → (τ : Ty) → τ.pdenote D

def PEnv.update {D : Type} (env : PEnv D)
    (name : String) (τ : Ty) (v : τ.pdenote D) : PEnv D :=
  fun n τ' =>
    if _ : n = name then
      if h : τ = τ' then h ▸ v else env n τ'
    else env n τ'

def Term.denote {D : Type} (env : PEnv D) :
    (t : Term) → Option ((τ : Ty) × τ.pdenote D)
  | .var name ty => some ⟨ty, env name ty⟩
  | .const name ty => some ⟨ty, env name ty⟩
  | .app f arg =>
    match f.denote env, arg.denote env with
    | some ⟨.arr α β, fv⟩, some ⟨α', av⟩ =>
      if h : α = α' then some ⟨β, fv (h ▸ av)⟩ else none
    | _, _ => none
  | .lam name ty body =>
      match body.typeOf with
      | some β =>
        some ⟨.arr ty β, fun x =>
          match body.denote (env.update name ty x) with
          | some ⟨β', v⟩ => if h : β' = β then h ▸ v else env name β
          | none => env name β⟩
      | none => none
  | .eq t1 t2 =>
    match t1.denote env, t2.denote env with
    | some ⟨α, v1⟩, some ⟨β, v2⟩ =>
      if h : α = β then some ⟨.prop, v1 = (h ▸ v2)⟩ else none
    | _, _ => none
  | .impl f1 f2 =>
    match f1.denote env, f2.denote env with
    | some ⟨.prop, p1⟩, some ⟨.prop, p2⟩ => some ⟨.prop, p1 → p2⟩
    | _, _ => none
  | .conj f1 f2 =>
    match f1.denote env, f2.denote env with
    | some ⟨.prop, p1⟩, some ⟨.prop, p2⟩ => some ⟨.prop, p1 ∧ p2⟩
    | _, _ => none
  | .neg f =>
    match f.denote env with
    | some ⟨.prop, p⟩ => some ⟨.prop, ¬ p⟩
    | _ => none
  | .forall_ name ty body =>
    match body.typeOf with
    | some .prop =>
      some ⟨.prop, ∀ x : ty.pdenote D,
        match body.denote (env.update name ty x) with
        | some ⟨.prop, p⟩ => p
        | _ => False⟩
    | _ => none
```

Note that in `Term.denote`, the `Classical.choice` fallback for `lam` is only needed when `D` might be empty; if we assume `[Nonempty D]`, every `Ty.pdenote D` is inhabited. Let us define `Term.holds` and `Term.Valid` for formulas of type `Ty.prop`:

```lean
def Term.holds {D : Type} (env : PEnv D) (t : Term) : Prop :=
  match t.denote env with
  | some ⟨.prop, p⟩ => p
  | _ => False

def Term.Valid (t : Term) : Prop :=
  ∀ (D : Type) (env : PEnv D), t.holds env
```

Using `Term.Valid`, we can prove that `existsUniversalModal` is valid over *every* domain `D` (take `Φ := fun _ => True`):

```lean
theorem existsUniversalModal_valid : existsUniversalModal.Valid := by
  intro D env
  simp [existsUniversalModal, Term.holds, Term.denote, Term.typeOf,
        predTy, thirdOrderTy]
  refine ⟨fun _ => True, ?_⟩
  intro P
  simp [PEnv.update]
```

::::exercise (rating := 3) (name := "ex-hol-valid")
Prove that `leibnizHOL` is valid over every domain `D`. Hint: unfold `Term.holds` and `Term.denote`, introduce `a`, `b`, and the hypothesis `h`, then specialize `h` to `fun z => a = z`.

```lean
theorem leibnizHOL_valid : leibnizHOL.Valid := by
  solution!
    intro D env
    simp [leibnizHOL, Term.holds, Term.denote, Term.typeOf, predTy]
    intro a b h
    have ha := h (fun z => a = z)
    simp [PEnv.update] at ha
    exact ha
```
::::

```lean
end HOL
```
