**Third-Order Logic (TOL)** sits one step above Second-Order Logic (SOL) in the hierarchy of classical logics, and is a finite-order fragment of Higher-Order Logic (HOL).

### 1. The Hierarchy of Orders

In logic, types are stratified by **order**:
* **Order 0 (Individuals):** elements $x \in D$ of the domain of discourse (type $\iota$).
* **Order 1 (Properties and Relations on Individuals):** subsets of $D$ or $n$-ary relations on $D$, such as $P : \iota \to o$ or $R : \iota \to \iota \to o$.
* **Order 2 (Properties of Properties / Families of Sets):** predicates or relations whose arguments are order-1 objects, such as $\mathcal{F} : (\iota \to o) \to o$ (a collection of subsets of $D$) or $\mathcal{K} : (\iota \to \iota \to o) \to o$ (a property of binary relations).

In general, **$k$-th order logic** allows quantification over objects up to order $k - 1$:
* **First-Order Logic (FOL):** quantifies only over order-0 objects (individuals).
* **Second-Order Logic (SOL):** quantifies over order-0 and order-1 objects (individuals, sets, relations).
* **Third-Order Logic (TOL):** quantifies over order-0, order-1, and order-2 objects (individuals, sets/relations, and families of sets/relations).
* **Higher-Order Logic (HOL / $\omega$-order logic):** allows quantification over all finite orders.

---

### 2. Why Third-Order Logic?

Many standard mathematical structures are naturally **third-order** because they are defined as *collections of subsets* of a domain $D$, and we often want to quantify over those collections:

1. **Topology:**
   A topology on a set $D$ is a family $\mathcal{T} \subseteq \mathcal{P}(D)$ of "open sets" satisfying:
   * $\emptyset \in \mathcal{T}$ and $D \in \mathcal{T}$,
   * $\mathcal{T}$ is closed under finite intersections,
   * $\mathcal{T}$ is closed under arbitrary unions.

   Here $\mathcal{T}$ is an **order-2** object (type $(D \to \text{Prop}) \to \text{Prop}$). Stating *"there exists a Hausdorff topology on $D$"* requires:
   * $\exists \mathcal{T}$ (3rd-order quantifier over topologies),
   * $\forall U, V$ (2nd-order quantifiers over open sets),
   * $\forall x, y$ (1st-order quantifiers over points).

2. **Frege–Russell Cardinal Numbers:**
   In logicist foundations of mathematics, the cardinal number of a set $A \subseteq D$ is the *equivalence class of all sets $B \subseteq D$ equinumerous with $A$*. That equivalence class is a family of subsets—an order-2 object. Quantifying over cardinal numbers in this sense is third-order.

3. **Properties of Relations and Filters/Ultrafilters:**
   An **ultrafilter** on $D$ is a non-empty family $\mathcal{U} \subseteq \mathcal{P}(D)$ closed under supersets and finite intersections, such that for every $A \subseteq D$, either $A \in \mathcal{U}$ or $(D \setminus A) \in \mathcal{U}$. Proving or stating the existence of a non-principal ultrafilter is a third-order statement.

---

### 3. Third-Order Logic in Lean 4

In Lean's `Prop`, third-order quantification is written directly using higher-order function types. For example, we can define what it means for a family of subsets `T : (D → Prop) → Prop` to be a **Hausdorff ($T_2$) topology** (simplified here with binary unions/intersections for readability) and state a third-order existence property:

```lean
def IsTopology {D : Type} (T : (D → Prop) → Prop) : Prop :=
  T (fun _ => False) ∧
  T (fun _ => True) ∧
  (∀ U V : D → Prop, T U → T V → T (fun x => U x ∧ V x)) ∧
  (∀ F : (D → Prop) → Prop, (∀ U, F U → T U) → T (fun x => ∃ U, F U ∧ U x))

def IsHausdorff {D : Type} (T : (D → Prop) → Prop) : Prop :=
  ∀ x y : D, x ≠ y →
    ∃ U V : D → Prop, T U ∧ T V ∧ U x ∧ V y ∧ (∀ z, ¬ (U z ∧ V z))

-- A third-order statement: D admits a Hausdorff topology
def AdmitsHausdorff (D : Type) : Prop :=
  ∃ T : (D → Prop) → Prop, IsTopology T ∧ IsHausdorff T
```

Notice that `IsTopology` itself uses a third-order quantifier `∀ F : (D → Prop) → Prop` to express closure under arbitrary unions of a family `F` of open sets!

Using the simple type theory (`HOL.Ty`) from the Higher-Order Logic chapter, Third-Order Logic corresponds to restricting types to order $\le 2$:
* `ι` (order 0)
* `ι → o`, `ι → ι → o` (order 1)
* `(ι → o) → o`, `(ι → ι → o) → o` (order 2)

In fact, the `existsUniversalModal` example from the HOL chapter—
$$\exists \Phi : (\iota \to o) \to o,\; \forall P : \iota \to o,\; \Phi(P)$$
—is a **third-order** formula, and over a finite domain of size $n$ (such as `Fin 2`), there are $2^{2^n}$ order-2 unary predicates, so third-order formulas over small finite domains remain decidable by exhaustive search.

---

### 4. Meta-theoretic Properties

Because Third-Order Logic properly contains Second-Order Logic, it inherits all the meta-theoretic limitations of standard SOL:
* **Incompleteness:** Under standard (full) semantics, there is no sound and complete effective proof system.
* **Failure of Compactness and Löwenheim–Skolem:** Just like SOL, TOL can characterize infinite structures up to isomorphism (categoricity).
* **Henkin Semantics:** If we interpret order-1 and order-2 quantifiers over *general models* (restricted collections of relations closed under definability) rather than full power sets, completeness, compactness, and Löwenheim–Skolem are restored, and TOL reduces to a 3-sorted first-order logic.
