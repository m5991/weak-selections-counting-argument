/-
Licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# A weakly orderable strongly zero-dimensional space with few continuous weak selections

Let `F_2(X)` be the family of the subsets of `X` with one or two points, with the Vietoris topology. A weak selection for `X` is a
map `f : F_2(X) → X` with `f S ∈ S` for every `S`. V. Gutev, *Extension of hyperspace selections*, arXiv:2310.19085v2, Question 7:
"If X is a (strongly) zero-dimensional weakly orderable space, then is it true that for every discrete Z ∈ F(X), each weak
selection for Z can be extended to a continuous weak selection for X?" Here `F(X)` is the family of the nonempty closed sets.

`question_7`: the answer is no. `exists_space`: there is an example that is also separable and locally compact.

The space consists of the irrational numbers and of the middles `node n k` of the dyadic intervals, with a topology that is finer
than that of the real line: the points `node n k` are isolated, and a neighbourhood of an irrational number `x` contains `x` and the
middles of almost all dyadic intervals of the form `[k / 2 ^ n, (k + 1) / 2 ^ n)` with `n ≥ 0` that contain `x`. The irrational
numbers are a closed discrete set `Z`. This set has more weak selections than the separable space has continuous ones. The written
proof is in `PROOF.md`. The general lemmas before `eventually_chosen` are taken from
https://github.com/m5991/weak-selections-closed-discrete-sets (Apache License 2.0).
-/

/-! ## Definitions

The definitions of `IsSelection`, `HasSelection` and `finiteFamily` are copied unchanged from google-deepmind/formal-conjectures
(Apache License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

open TopologicalSpace Set

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

/-- `X` is weakly orderable: there is a linear order whose order topology is contained in the
topology of `X`. -/
def WeaklyOrderable (X : Type*) [t : TopologicalSpace X] : Prop :=
  ∃ _ : LinearOrder X, t ≤ Preorder.topology X

open Topology Filter

/-- Every continuous weak selection for `Z` can be extended to a continuous weak selection
for `X`. -/
def WeakSelectionsExtend {X : Type*} [TopologicalSpace X] (Z : Set X) : Prop :=
  ∀ η, IsSelection {S | S ∈ finiteFamily X 2 ∧ S ⊆ Z} η →
    ∃ f, IsSelection (finiteFamily X 2) f ∧ ∀ S ∈ finiteFamily X 2, S ⊆ Z → f S = η S

/-- `X` is strongly zero-dimensional: if `f` is a continuous function, then the sets `{f ≤ 0}` and `{1 ≤ f}` are separated by a
clopen set. For completely regular spaces this means that the covering dimension is at most zero (with finite covers by
functionally open sets, as usual for spaces that are not normal). -/
def StronglyZeroDimensional (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → ∃ C : Set X, IsClopen C ∧ (∀ x, f x ≤ 0 → x ∈ C) ∧ ∀ x, 1 ≤ f x → x ∉ C

/-! ## The proof -/

namespace CountingSelections

/-! ### Neighbourhoods in the hyperspace, and weak selections from relations -/

section Topology

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

/-- `A` is contained in the union of the sets `V x`, `x ∈ S`, and meets each of them. -/
def Close (V : X → Set X) (S : Finset X) (A : Set X) : Prop :=
  (A ⊆ ⋃ x ∈ S, V x) ∧ ∀ x ∈ S, (A ∩ V x).Nonempty

theorem eventually_close {V : X → Set X} {S : Finset X} (hV : ∀ x, IsOpen (V x))
    (hx : ∀ x ∈ S, x ∈ V x) : ∀ᶠ A in 𝓝 (S : Set X), Close V S A := by
  have h1 : IsOpen (⋃ x ∈ S, V x) := isOpen_biUnion fun x _ => hV x
  have h2 : (S : Set X) ⊆ ⋃ x ∈ S, V x := fun x hxS => mem_iUnion₂.2 ⟨x, hxS, hx x hxS⟩
  have h3 : ∀ᶠ A in 𝓝 (S : Set X), ∀ x ∈ S, (A ∩ V x).Nonempty := by
    rw [Finset.eventually_all]
    intro x hxS
    exact (TopologicalSpace.vietoris.isOpen_inter_nonempty_of_isOpen (hV x)).mem_nhds
      ⟨x, hxS, hx x hxS⟩
  filter_upwards [h1.powerset_vietoris.mem_nhds h2, h3] with A hA hA'
  exact ⟨hA, hA'⟩

theorem exists_close {R : Finset X} {O : Set (Set X)} (hO : O ∈ 𝓝 (R : Set X)) :
    ∃ W : X → Set X, (∀ x, IsOpen (W x)) ∧ (∀ x ∈ R, x ∈ W x) ∧ ∀ A, Close W R A → A ∈ O := by
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 hO
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  refine ⟨fun x => ⋂ U ∈ {U ∈ u | x ∈ U}, U, fun x => ?_, fun x _ => ?_,
    fun A hA => hO'O (hBO ⟨?_, ?_⟩)⟩
  · exact (hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1
  · exact mem_iInter₂.2 fun U hU => hU.2
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hA.1 hy)
    obtain ⟨U, hU, hxU⟩ := h1 (Finset.mem_coe.2 hx)
    exact ⟨U, hU, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨x, hx, hxU⟩ := h2 U hU
    obtain ⟨y, hy, hyx⟩ := hA.2 x (Finset.mem_coe.1 hx)
    exact ⟨y, hy, mem_iInter₂.1 hyx U ⟨hU, hxU⟩⟩

/-- A relation that decides every pair of different points and is stable near every such pair gives
a continuous weak selection. -/
theorem hasSelection_two [T2Space X] [Nonempty X] (R : X → X → Prop)
    (htot : ∀ p q, p ≠ q → (R p q ↔ ¬ R q p))
    (hopen : ∀ p q, p ≠ q → R p q → ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧
      ∀ p' ∈ U, ∀ q' ∈ V, R p' q') : HasSelection (finiteFamily X 2) := by
  classical
  -- every set in the family is `{a, b}` with `a = b` or `R a b`
  have h1 : ∀ A ∈ finiteFamily X 2, ∃ a b, A = {a, b} ∧ (a = b ∨ R a b) := by
    rintro A ⟨hne, hA⟩
    rcases hA.lt_or_eq with h | h
    · have h3 : A.encard ≤ 1 := by
        have h4 : A.Finite := Set.finite_of_encard_le_coe hA
        rw [h4.encard_eq_coe_toFinset_card] at h ⊢
        norm_cast at h ⊢
        omega
      obtain ⟨a, rfl⟩ := Set.encard_eq_one.1 (h3.antisymm (Set.one_le_encard_iff_nonempty.2 hne))
      exact ⟨a, a, by simp, Or.inl rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.1 (by simpa using h)
      by_cases hR : R a b
      · exact ⟨a, b, rfl, Or.inr hR⟩
      · exact ⟨b, a, Set.pair_comm a b, Or.inr ((htot b a hab.symm).2 hR)⟩
  have h2 : ∀ A : Set X, ∃ a, A ∈ finiteFamily X 2 → ∃ b, A = {a, b} ∧ (a = b ∨ R a b) := by
    intro A
    by_cases hA : A ∈ finiteFamily X 2
    · obtain ⟨a, b, h⟩ := h1 A hA
      exact ⟨a, fun _ => ⟨b, h⟩⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hA⟩
  choose f hf using h2
  have hmem : ∀ A ∈ finiteFamily X 2, f A ∈ A := by
    intro A hA
    obtain ⟨b, hAb, -⟩ := hf A hA
    have h3 : f A ∈ ({f A, b} : Set X) := Set.mem_insert _ _
    rwa [← hAb] at h3
  refine ⟨f, ?_, hmem⟩
  · intro A hA
    obtain ⟨b, hAb, hab⟩ := hf A hA
    set a := f A with ha
    rw [ContinuousWithinAt, tendsto_nhds]
    intro O hO haO
    rw [← ha] at haO
    have key : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ U ⊆ O ∧
        ∀ p ∈ U, ∀ q ∈ V, p = q ∨ (¬ R q p) ∨ a = b := by
      by_cases h : a = b
      · exact ⟨O, O, hO, hO, haO, h ▸ haO, subset_rfl, fun _ _ _ _ => Or.inr (Or.inr h)⟩
      · obtain ⟨U, V, hU, hV, hpU, hqV, h3⟩ := hopen a b h (hab.resolve_left h)
        refine ⟨U ∩ O, V, hU.inter hO, hV, ⟨hpU, haO⟩, hqV, inter_subset_right, ?_⟩
        intro p hp q hq
        by_cases hpq : p = q
        · exact Or.inl hpq
        · exact Or.inr (Or.inl ((htot p q hpq).1 (h3 p hp.1 q hq)))
    obtain ⟨U, V, hU, hV, haU, hbV, hUO, h3⟩ := key
    by_cases h : a = b
    · -- a one-point set
      have hAO : (({a} : Finset X) : Set X) = A := by rw [hAb, ← h]; simp
      have h4 := eventually_close (V := fun _ => O) (S := {a}) (fun _ => hO) (by simpa using haO)
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      simpa using hA'.1 (hmem A' hA'D)
    · obtain ⟨U₀, V₀, hU₀, hV₀, haU₀, hbV₀, hd⟩ := t2_separation h
      have hAO : (({a, b} : Finset X) : Set X) = A := by rw [hAb]; simp
      have h4 := eventually_close (V := fun x => if x = a then U ∩ U₀ else if x = b then V ∩ V₀
        else univ) (S := {a, b}) (fun x => by
          split_ifs
          · exact hU.inter hU₀
          · exact hV.inter hV₀
          · exact isOpen_univ) (by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp [haU, haU₀]
          · rw [Finset.mem_singleton] at hx
            subst hx
            simp [Ne.symm h, hbV, hbV₀])
      rw [hAO] at h4
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with A' hA' hA'D
      obtain ⟨b', hb', hR'⟩ := hf A' hA'D
      set a' := f A' with ha'
      have hUV : ∀ z ∈ A', z ∈ U ∩ U₀ ∨ z ∈ V ∩ V₀ := by
        intro z hz
        have := hA'.1 hz
        simpa [Ne.symm h] using this
      have hU' : ∃ z ∈ A', z ∈ U ∩ U₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 a (by simp)
        exact ⟨z, hz, by simpa using hz'⟩
      have hV' : ∃ z ∈ A', z ∈ V ∩ V₀ := by
        obtain ⟨z, hz, hz'⟩ := hA'.2 b (by simp)
        exact ⟨z, hz, by simpa [Ne.symm h] using hz'⟩
      have hdis : ∀ z, z ∈ U ∩ U₀ → z ∈ V ∩ V₀ → False := fun z h1 h2 =>
        Set.disjoint_left.1 hd h1.2 h2.2
      rcases hUV a' (hmem A' hA'D) with h5 | h5
      · exact hUO h5.1
      · exfalso
        obtain ⟨z, hz, hzU⟩ := hU'
        rw [hb'] at hz
        rcases hz with rfl | hz
        · exact hdis _ hzU h5
        · rw [Set.mem_singleton_iff] at hz
          subst hz
          have hne : a' ≠ z := by rintro h6; exact hdis z hzU (h6 ▸ h5)
          rcases h3 z hzU.1 a' h5.1 with h6 | h6 | h6
          · exact hne h6.symm
          · exact h6 (hR'.resolve_left hne)
          · exact h h6

end Topology

section Separate

variable {X : Type*} [TopologicalSpace X]

theorem weaklyOrderable_of_injective {h : X → ℝ} (hc : Continuous h) (hi : Function.Injective h) :
    WeaklyOrderable X := by
  refine ⟨LinearOrder.lift' h hi, ?_⟩
  refine le_generateFrom ?_
  rintro s ⟨a, rfl | rfl⟩
  · exact isOpen_Ioi.preimage hc
  · exact isOpen_Iio.preimage hc

theorem lt_separated {Y : Type*} [LinearOrder Y] {a b : Y} (h : a < b) :
    ∃ U V : Set Y, @IsOpen Y (Preorder.topology Y) U ∧ @IsOpen Y (Preorder.topology Y) V ∧
      a ∈ U ∧ b ∈ V ∧ ∀ a' ∈ U, ∀ b' ∈ V, a' < b' := by
  let := Preorder.topology Y
  have : OrderTopology Y := ⟨rfl⟩
  exact order_separated h

theorem hasSelection_of_weaklyOrderable [T2Space X] [Nonempty X] (h : WeaklyOrderable X) :
    HasSelection (finiteFamily X 2) := by
  obtain ⟨o, ho⟩ := h
  refine hasSelection_two (fun p q => p < q) (fun p q hpq => ?_) (fun p q _ h => ?_)
  · exact ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.1 h) hpq⟩
  · obtain ⟨U, V, hU, hV, hp, hq, h1⟩ := lt_separated h
    exact ⟨U, V, ho U hU, ho V hV, hp, hq, h1⟩

end Separate

/-! ### Selections for discrete sets, and extensions -/

section Extend

variable {X : Type*} [TopologicalSpace X]

attribute [local instance] TopologicalSpace.vietoris

omit [TopologicalSpace X] in
theorem finite_of_mem {n : ℕ} {S : Set X} (h : S ∈ finiteFamily X n) : S.Finite :=
  Set.finite_of_encard_le_coe h.2

/-- Every selection for the small subsets of a discrete set is continuous. -/
theorem isSelection_of_discrete {Z : Set X} [DiscreteTopology Z] {n : ℕ} {η : Set X → X}
    (h : ∀ S ∈ finiteFamily X n, S ⊆ Z → η S ∈ S) :
    IsSelection {S | S ∈ finiteFamily X n ∧ S ⊆ Z} η := by
  refine ⟨?_, fun S hS => h S hS.1 hS.2⟩
  have h1 : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (x ∈ Z → V ∩ Z ⊆ {x}) := by
    intro x
    by_cases hx : x ∈ Z
    · obtain ⟨V, hV, h2⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨x, hx⟩} : Set Z))
      refine ⟨V, hV, ?_, fun _ y hy => ?_⟩
      · have : (⟨x, hx⟩ : Z) ∈ Subtype.val ⁻¹' V := by rw [h2]; rfl
        exact this
      · have : (⟨y, hy.2⟩ : Z) ∈ Subtype.val ⁻¹' V := hy.1
        rw [h2] at this
        exact congrArg Subtype.val this
    · exact ⟨Set.univ, isOpen_univ, trivial, fun h => absurd h hx⟩
  choose V hV hxV hVZ using h1
  rintro S ⟨hS, hSZ⟩
  obtain ⟨T, rfl⟩ := (finite_of_mem hS).exists_finset_coe
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [eventually_close (S := T) hV fun x _ => hxV x] with A hA hAZ
  congr 1
  refine Set.Subset.antisymm (fun x hx => ?_) fun y hy => ?_
  · obtain ⟨y, hy, h3⟩ := hA.2 x hx
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hy
  · obtain ⟨x, hx, h3⟩ := mem_iUnion₂.1 (hA.1 hy)
    have h4 : y = x := hVZ x (hSZ hx) ⟨h3, hAZ.2 hy⟩
    exact h4 ▸ hx

omit [TopologicalSpace X] in
theorem pair_mem (x b : X) : ({x, b} : Set X) ∈ finiteFamily X 2 :=
  ⟨⟨x, Or.inl rfl⟩, (Set.encard_insert_le ({b} : Set X) x).trans (by
    rw [Set.encard_singleton]; norm_num)⟩

end Extend

/-- A continuous weak selection chooses `u n` from `{u n, v n}` for large `n`, if it chooses the limit of the `u n` from the pair of
the two limits. -/
theorem eventually_chosen {X : Type*} [TopologicalSpace X] [T2Space X] {f : Set X → X} (hf : IsSelection (finiteFamily X 2) f)
    {a b : X} (hab : a ≠ b) (h : f {a, b} = a) {u v : ℕ → X} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    ∀ᶠ n in atTop, f {u n, v n} = u n ∧ u n ≠ v n := by
  classical
  let := TopologicalSpace.vietoris X
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hab
  have h1 : ∀ᶠ B in 𝓝 ((({a, b} : Finset X)) : Set X), B ∈ finiteFamily X 2 → f B ∈ U := by
    have h2 := hf.1 _ (pair_mem a b)
    have h3 := h2 (hU.mem_nhds (h.symm ▸ haU))
    rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h3
    simpa using h3
  obtain ⟨W, hW, hxW, h2⟩ := exists_close h1
  filter_upwards [hu ((hW a).mem_nhds (hxW a (by simp))), hv ((hW b).mem_nhds (hxW b (by simp))), hv (hV.mem_nhds hbV),
    hu (hU.mem_nhds haU)] with n h3 h4 h5 h6
  have h7 : f {u n, v n} ∈ U := by
    refine h2 _ ⟨?_, ?_⟩ (pair_mem _ _)
    · rintro y (rfl | rfl)
      · exact mem_iUnion₂.2 ⟨a, by simp, h3⟩
      · exact mem_iUnion₂.2 ⟨b, by simp, h4⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨u n, Or.inl rfl, h3⟩
      · rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨v n, Or.inr rfl, h4⟩
  have h8 : ∀ y, y ∈ U → y ∉ V := fun y hy hy' => Set.disjoint_left.1 hUV hy hy'
  refine ⟨?_, fun h9 => h8 _ h6 (h9 ▸ h5)⟩
  rcases hf.2 _ (pair_mem (u n) (v n)) with h9 | h9
  · exact h9
  · exact (h8 _ h7 (h9.symm ▸ h5)).elim

/-! ### The space -/

/-- the irrational numbers -/
abbrev Irr := {x : ℝ // Irrational x}

/-- The points of the space: `node n k` stands for the number `(2 * k + 1) / 2 ^ (n + 1)`, the middle of the interval from
`k / 2 ^ n` to `(k + 1) / 2 ^ n`, and `irr x` for the irrational number `x`. -/
inductive Sp
  | node (n : ℕ) (k : ℤ)
  | irr (x : Irr)

/-- the middle of the interval of length `1 / 2 ^ n` that contains `x` -/
noncomputable def near (n : ℕ) (x : Irr) : Sp := Sp.node n ⌊(2 : ℝ) ^ n * x⌋

/-- The points `node n k` are isolated, and the sequence `near n x` converges to `irr x`. -/
instance : TopologicalSpace Sp where
  IsOpen U := ∀ x : Irr, Sp.irr x ∈ U → ∀ᶠ n in atTop, near n x ∈ U
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ => trivial
  isOpen_inter := fun _ _ hU hV x hx => (hU x hx.1).and (hV x hx.2)
  isOpen_sUnion := fun _ hS x ⟨U, hU, hx⟩ => (hS U hU x hx).mono fun _ hn => ⟨U, hU, hn⟩

theorem isOpen_sp {U : Set Sp} : IsOpen U ↔ ∀ x : Irr, Sp.irr x ∈ U → ∀ᶠ n in atTop, near n x ∈ U := Iff.rfl

theorem tendsto_near (x : Irr) : Tendsto (fun n => near n x) atTop (𝓝 (Sp.irr x)) := by
  intro U hU
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 hU
  exact (isOpen_sp.1 hV x hx).mono fun n hn => hVU hn

/-- the real number of a point -/
noncomputable def val : Sp → ℝ
  | Sp.node n k => (2 * k + 1) / 2 ^ (n + 1)
  | Sp.irr x => x

theorem abs_val_near_sub_le (n : ℕ) (x : Irr) : |val (near n x) - x| ≤ (1 / 2) ^ n := by
  have h1 := Int.floor_le ((2 : ℝ) ^ n * x)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  have h4 : val (near n x) - x = ((⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1 / 2 - 2 ^ n * x) * (1 / 2) ^ n := by
    simp only [val, near, pow_succ, one_div, inv_pow]
    field_simp
  rw [h4, abs_mul, abs_of_pos (show (0 : ℝ) < (1 / 2) ^ n by positivity)]
  exact mul_le_of_le_one_left (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem tendsto_val_near (x : Irr) : Tendsto (fun n => val (near n x)) atTop (𝓝 (x : ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Real.dist_eq]
  exact abs_val_near_sub_le n x

/-- The topology is finer than the topology of the real numbers. -/
theorem continuous_val : Continuous val :=
  continuous_def.2 fun _ hU x hx => tendsto_val_near x (hU.mem_nhds hx)

theorem node_ne_of_lt {n m : ℕ} (k l : ℤ) (h : n < m) : val (Sp.node n k) ≠ val (Sp.node m l) := by
  intro h1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  simp only [val] at h1
  rw [div_eq_div_iff (by positivity) (by positivity)] at h1
  have h2 : (2 * (k : ℝ) + 1) * 2 ^ d * 2 * 2 ^ (n + 1) = (2 * l + 1) * 2 ^ (n + 1) := by
    rw [← h1]
    ring
  have h3 := mul_right_cancel₀ (by positivity) h2
  have h4 : (2 * k + 1) * 2 ^ d * 2 = 2 * l + 1 := by exact_mod_cast h3
  omega

theorem injective_val : Function.Injective val := by
  have h1 : ∀ n k (x : Irr), val (Sp.node n k) ≠ x := by
    intro n k x h
    exact x.2 ⟨(2 * k + 1) / 2 ^ (n + 1), by rw [← h]; simp [val]⟩
  rintro (⟨n, k⟩ | x) (⟨m, l⟩ | y) h
  · rcases lt_trichotomy n m with h2 | rfl | h2
    · exact (node_ne_of_lt k l h2 h).elim
    · simp only [val] at h
      rw [div_left_inj₀ (by positivity)] at h
      have h3 : 2 * k + 1 = 2 * l + 1 := by exact_mod_cast h
      rw [show k = l by omega]
    · exact (node_ne_of_lt l k h2 h.symm).elim
  · exact (h1 n k y h).elim
  · exact (h1 m l x h.symm).elim
  · exact congrArg _ (Subtype.ext h)

instance : T2Space Sp := T2Space.of_injective_continuous injective_val continuous_val

theorem isClopen_node (n : ℕ) (k : ℤ) : IsClopen ({Sp.node n k} : Set Sp) :=
  ⟨isClosed_singleton, isOpen_sp.2 fun _ hx => Sp.noConfusion (mem_singleton_iff.1 hx)⟩

/-- the point `irr x` with a tail of its sequence -/
noncomputable def tail (x : Irr) (N : ℕ) : Set Sp := insert (Sp.irr x) (range fun n => near (n + N) x)

theorem isCompact_tail (x : Irr) (N : ℕ) : IsCompact (tail x N) :=
  ((tendsto_add_atTop_iff_nat N).2 (tendsto_near x)).isCompact_insert_range

theorem isClopen_tail (x : Irr) (N : ℕ) : IsClopen (tail x N) := by
  refine ⟨(isCompact_tail x N).isClosed, isOpen_sp.2 fun y hy => ?_⟩
  rcases hy with hy | ⟨n, hn⟩
  · cases hy
    filter_upwards [eventually_ge_atTop N] with n hn
    exact Or.inr ⟨n - N, by simp only [Nat.sub_add_cancel hn]⟩
  · exact Sp.noConfusion hn

theorem exists_tail {U : Set Sp} (hU : IsOpen U) {x : Irr} (hx : Sp.irr x ∈ U) : ∃ N, tail x N ⊆ U := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (isOpen_sp.1 hU x hx)
  refine ⟨N, ?_⟩
  rintro y (rfl | ⟨n, rfl⟩)
  · exact hx
  · exact hN _ (Nat.le_add_left N n)

/-- a compact clopen neighbourhood in a given open set -/
theorem exists_compact_clopen {U : Set Sp} (hU : IsOpen U) {p : Sp} (hp : p ∈ U) :
    ∃ C, IsClopen C ∧ IsCompact C ∧ p ∈ C ∧ C ⊆ U := by
  rcases p with ⟨n, k⟩ | x
  · exact ⟨_, isClopen_node n k, isCompact_singleton, rfl, singleton_subset_iff.2 hp⟩
  · obtain ⟨N, hN⟩ := exists_tail hU hp
    exact ⟨_, isClopen_tail x N, isCompact_tail x N, Or.inl rfl, hN⟩

theorem isTopologicalBasis_clopen : IsTopologicalBasis {s : Set Sp | IsClopen s} :=
  isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.isOpen) fun _ _ hp hU => by
    obtain ⟨C, h1, -, h2, h3⟩ := exists_compact_clopen hU hp
    exact ⟨C, h1, h2, h3⟩

instance : LocallyCompactSpace Sp := ⟨fun p U hU => by
  obtain ⟨V, hVU, hV, hp⟩ := mem_nhds_iff.1 hU
  obtain ⟨C, h1, h2, h3, h4⟩ := exists_compact_clopen hV hp
  exact ⟨C, h1.isOpen.mem_nhds h3, h4.trans hVU, h2⟩⟩

instance : SeparableSpace Sp := by
  refine ⟨range fun p : ℕ × ℤ => Sp.node p.1 p.2, countable_range _, dense_iff_inter_open.2 fun U hU ⟨p, hp⟩ => ?_⟩
  rcases p with ⟨n, k⟩ | x
  · exact ⟨_, hp, ⟨(n, k), rfl⟩⟩
  · obtain ⟨n, hn⟩ := (isOpen_sp.1 hU x hp).exists
    exact ⟨_, hn, ⟨(n, _), rfl⟩⟩

/-! ### The space is strongly zero-dimensional -/

/-- The decision for the point `node n k`: yes if `f ≤ 1 / 3`, no if `2 / 3 ≤ f`, and in all other cases the decision for the
interval of the length `1 / 2 ^ (n - 1)` that contains the interval of this point. -/
def dec (f : Sp → ℝ) : ℕ → ℤ → Prop
  | 0, k => f (Sp.node 0 k) ≤ 1 / 3
  | n + 1, k => f (Sp.node (n + 1) k) ≤ 1 / 3 ∨ (f (Sp.node (n + 1) k) < 2 / 3 ∧ dec f n (k / 2))

theorem dec_of_le {f : Sp → ℝ} {n : ℕ} {k : ℤ} (h : f (Sp.node n k) ≤ 1 / 3) : dec f n k := by
  cases n with
  | zero => exact h
  | succ n => exact Or.inl h

theorem not_dec_of_le {f : Sp → ℝ} {n : ℕ} {k : ℤ} (h : 2 / 3 ≤ f (Sp.node n k)) : ¬ dec f n k := by
  cases n with
  | zero => exact fun h1 => by linarith [show f (Sp.node 0 k) ≤ 1 / 3 from h1]
  | succ n =>
    rintro (h1 | h1)
    · linarith
    · linarith [h1.1]

theorem floor_succ (n : ℕ) (x : ℝ) : ⌊(2 : ℝ) ^ (n + 1) * x⌋ / 2 = ⌊(2 : ℝ) ^ n * x⌋ := by
  have h := Int.floor_div_natCast ((2 : ℝ) ^ (n + 1) * x) 2
  rw [Nat.cast_ofNat, show (2 : ℝ) ^ (n + 1) * x / 2 = 2 ^ n * x by ring] at h
  exact h.symm

theorem dec_succ (f : Sp → ℝ) (n : ℕ) (x : Irr) : dec f (n + 1) ⌊(2 : ℝ) ^ (n + 1) * x⌋ ↔
    f (near (n + 1) x) ≤ 1 / 3 ∨ (f (near (n + 1) x) < 2 / 3 ∧ dec f n ⌊(2 : ℝ) ^ n * x⌋) := by
  rw [dec, floor_succ]
  rfl

/-- For every irrational number the decisions do not change any more from some `n` on. -/
theorem eventually_dec {f : Sp → ℝ} (hf : Continuous f) (x : Irr) : (∀ᶠ n in atTop, dec f n ⌊(2 : ℝ) ^ n * x⌋) ∨
    ∀ᶠ n in atTop, ¬ dec f n ⌊(2 : ℝ) ^ n * x⌋ := by
  have h1 : Tendsto (fun n => f (near n x)) atTop (𝓝 (f (Sp.irr x))) := (hf.tendsto _).comp (tendsto_near x)
  rcases lt_or_ge (f (Sp.irr x)) (2 / 3) with h2 | h2
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds h2))
    by_cases h3 : ∃ n ≥ N, dec f n ⌊(2 : ℝ) ^ n * x⌋
    · obtain ⟨n, hn, h4⟩ := h3
      refine Or.inl (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
      induction m, hm using Nat.le_induction with
      | base => exact h4
      | succ m hm ih => exact (dec_succ f m x).2 (Or.inr ⟨hN _ (by omega), ih⟩)
    · exact Or.inr (eventually_atTop.2 ⟨N, fun n hn h4 => h3 ⟨n, hn, h4⟩⟩)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (lt_mem_nhds (show (1 / 3 : ℝ) < f (Sp.irr x) by linarith)))
    by_cases h3 : ∃ n ≥ N, ¬ dec f n ⌊(2 : ℝ) ^ n * x⌋
    · obtain ⟨n, hn, h4⟩ := h3
      refine Or.inr (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
      induction m, hm using Nat.le_induction with
      | base => exact h4
      | succ m hm ih =>
        intro h5
        rcases (dec_succ f m x).1 h5 with h6 | h6
        · exact absurd h6 (not_le.2 (hN _ (by omega)))
        · exact ih h6.2
    · exact Or.inl (eventually_atTop.2 ⟨N, fun n hn => by_contra fun h4 => h3 ⟨n, hn, h4⟩⟩)

theorem stronglyZeroDimensional : StronglyZeroDimensional Sp := by
  intro f hf
  let C : Set Sp := {p | match p with
    | Sp.node n k => dec f n k
    | Sp.irr x => ∀ᶠ n in atTop, dec f n ⌊(2 : ℝ) ^ n * x⌋}
  have h1 : ∀ x : Irr, Tendsto (fun n => f (near n x)) atTop (𝓝 (f (Sp.irr x))) :=
    fun x => (hf.tendsto _).comp (tendsto_near x)
  refine ⟨C, ⟨isOpen_compl_iff.1 (isOpen_sp.2 fun x hx => ?_), isOpen_sp.2 fun x hx => hx⟩, ?_, ?_⟩
  · exact (eventually_dec hf x).resolve_left hx
  · rintro (⟨n, k⟩ | x) h
    · exact dec_of_le (h.trans (by norm_num))
    · exact ((h1 x).eventually (gt_mem_nhds (show f (Sp.irr x) < 1 / 3 by linarith))).mono fun n hn => dec_of_le hn.le
  · rintro (⟨n, k⟩ | x) h
    · exact not_dec_of_le (by linarith)
    · intro h2
      obtain ⟨n, h3, h4⟩ := (((h1 x).eventually (lt_mem_nhds (show (2 / 3 : ℝ) < f (Sp.irr x) by linarith))).and h2).exists
      exact not_dec_of_le h3.le h4

/-! ### The irrational numbers are a closed discrete set -/

/-- the closed discrete set -/
def Z : Set Sp := range Sp.irr

theorem isClosed_Z : IsClosed Z := ⟨isOpen_sp.2 fun x hx => (hx ⟨x, rfl⟩).elim⟩

instance : DiscreteTopology Z := by
  refine discreteTopology_iff_isOpen_singleton.2 ?_
  rintro ⟨_, x, rfl⟩
  refine isOpen_induced_iff.2 ⟨insert (Sp.irr x) Zᶜ, isOpen_sp.2 fun y hy => ?_, ?_⟩
  · rcases hy with hy | hy
    · refine Eventually.of_forall fun n => Or.inr ?_
      rintro ⟨z, hz⟩
      exact Sp.noConfusion hz
    · exact (hy ⟨y, rfl⟩).elim
  · ext ⟨p, hp⟩
    simp only [mem_preimage, mem_insert_iff, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => Subtype.ext (h.resolve_right (not_not.2 hp)), fun h => Or.inl (congrArg Subtype.val h)⟩

/-- the number `x + 1` -/
def nxt (x : Irr) : Irr := ⟨x + 1, by exact_mod_cast x.2.add_natCast 1⟩

theorem nxt_ne (x : Irr) : Sp.irr x ≠ Sp.irr (nxt x) := by
  intro h
  have h1 : (x : ℝ) = x + 1 := congrArg Subtype.val (Sp.irr.inj h)
  linarith

theorem pair_inj {x y : Irr} (h : ({Sp.irr x, Sp.irr (nxt x)} : Set Sp) = {Sp.irr y, Sp.irr (nxt y)}) : x = y := by
  have h1 : Sp.irr x ∈ ({Sp.irr y, Sp.irr (nxt y)} : Set Sp) := h ▸ Or.inl rfl
  have h2 : Sp.irr y ∈ ({Sp.irr x, Sp.irr (nxt x)} : Set Sp) := h ▸ Or.inl rfl
  rcases h1 with h1 | h1
  · exact Sp.irr.inj h1
  · rcases h2 with h2 | h2
    · exact (Sp.irr.inj h2).symm
    · have h3 : (x : ℝ) = y + 1 := congrArg Subtype.val (Sp.irr.inj h1)
      have h4 : (y : ℝ) = x + 1 := congrArg Subtype.val (Sp.irr.inj h2)
      linarith

/-- for every set `A` of irrational numbers there is a weak selection for `Z` that chooses `x` from `{x, x + 1}` if and only if
`x ∈ A` -/
theorem exists_weakSelection (A : Set Irr) : ∃ η, IsSelection {S | S ∈ finiteFamily Sp 2 ∧ S ⊆ Z} η ∧
    ∀ x, (x ∈ A → η {Sp.irr x, Sp.irr (nxt x)} = Sp.irr x) ∧ (x ∉ A → η {Sp.irr x, Sp.irr (nxt x)} = Sp.irr (nxt x)) := by
  classical
  let η : Set Sp → Sp := fun S =>
    if h : ∃ x, x ∈ A ∧ S = {Sp.irr x, Sp.irr (nxt x)} then Sp.irr h.choose
    else if h : ∃ x, S = {Sp.irr x, Sp.irr (nxt x)} then Sp.irr (nxt h.choose)
    else if h : S.Nonempty then h.some else Sp.node 0 0
  refine ⟨η, isSelection_of_discrete fun S hS _ => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simp only [η]
    split_ifs with h1 h2 h3
    · exact h1.choose_spec.2.symm.subset (Or.inl rfl)
    · exact h2.choose_spec.symm.subset (Or.inr rfl)
    · exact h3.some_mem
    · exact (h3 hS.1).elim
  · have h1 : ∃ y, y ∈ A ∧ ({Sp.irr x, Sp.irr (nxt x)} : Set Sp) = {Sp.irr y, Sp.irr (nxt y)} := ⟨x, hx, rfl⟩
    simp only [η, dite_eq_left h1]
    rw [← pair_inj h1.choose_spec.2]
  · have h1 : ¬ ∃ y, y ∈ A ∧ ({Sp.irr x, Sp.irr (nxt x)} : Set Sp) = {Sp.irr y, Sp.irr (nxt y)} :=
      fun ⟨y, hy, h⟩ => hx (pair_inj h ▸ hy)
    have h2 : ∃ y, ({Sp.irr x, Sp.irr (nxt x)} : Set Sp) = {Sp.irr y, Sp.irr (nxt y)} := ⟨x, rfl⟩
    simp only [η, dite_eq_right h1, dite_eq_left h2]
    rw [← pair_inj h2.choose_spec]

theorem mk_irr : Cardinal.mk Irr = Cardinal.continuum := by
  have h1 : Cardinal.mk (range ((↑) : ℚ → ℝ)) < Cardinal.mk ℝ := by
    rw [Cardinal.mk_real]
    exact (Cardinal.mk_le_aleph0_iff.2 (countable_range _).to_subtype).trans_lt Cardinal.aleph0_lt_continuum
  have h2 := Cardinal.mk_compl_of_infinite _ h1
  rw [Cardinal.mk_real] at h2
  exact h2

/-- **The main step.** Not every weak selection for `Z` can be extended to a continuous weak selection for the space, because `Z` has
more weak selections than the space has continuous ones. -/
theorem not_extend : ¬ WeakSelectionsExtend Z := by
  classical
  intro h
  have key : ∀ A : Set Irr, ∃ c : (ℕ × ℤ) × (ℕ × ℤ) → Bool, ∀ x : Irr,
      x ∈ A ↔ ∀ᶠ n in atTop, c ((n, ⌊(2 : ℝ) ^ n * x⌋), (n, ⌊(2 : ℝ) ^ n * nxt x⌋)) = true := by
    intro A
    obtain ⟨η, h1, h2⟩ := exists_weakSelection A
    obtain ⟨f, hf, h3⟩ := h η h1
    have h4 : ∀ x : Irr, f {Sp.irr x, Sp.irr (nxt x)} = η {Sp.irr x, Sp.irr (nxt x)} := fun x =>
      h3 _ (pair_mem _ _) (by rintro y (rfl | rfl) <;> exact ⟨_, rfl⟩)
    refine ⟨fun p => decide (f {Sp.node p.1.1 p.1.2, Sp.node p.2.1 p.2.2} = Sp.node p.1.1 p.1.2),
      fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have h5 := eventually_chosen hf (nxt_ne x) ((h4 x).trans ((h2 x).1 hx)) (tendsto_near x) (tendsto_near (nxt x))
      exact h5.mono fun n hn => decide_eq_true hn.1
    · by_contra hxA
      have h5 := (h4 x).trans ((h2 x).2 hxA)
      rw [Set.pair_comm] at h5
      have h6 := eventually_chosen hf (nxt_ne x).symm h5 (tendsto_near (nxt x)) (tendsto_near x)
      obtain ⟨n, h7, h8⟩ := (hx.and h6).exists
      have h9 : f {near n x, near n (nxt x)} = near n x := of_decide_eq_true h7
      rw [Set.pair_comm] at h9
      exact h8.2 (h8.1.symm.trans h9)
  choose c hc using key
  have hinj : Function.Injective c := by
    intro A B hAB
    ext x
    rw [hc A x, hc B x, hAB]
  have h1 := Cardinal.mk_le_of_injective hinj
  have h2 : Cardinal.mk ((ℕ × ℤ) × (ℕ × ℤ) → Bool) = Cardinal.continuum := by simp
  rw [Cardinal.mk_set, mk_irr, h2] at h1
  exact absurd (Cardinal.cantor Cardinal.continuum) (not_lt.2 h1)

/-! ### The result -/

/-- There is a separable locally compact Hausdorff space `X` with a base of clopen sets which is strongly zero-dimensional and
weakly orderable, and a nonempty closed discrete set `Z ⊆ X`, such that not every weak selection for `Z` can be extended to a
continuous weak selection for `X`. -/
theorem exists_space : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧ LocallyCompactSpace X ∧ SeparableSpace X ∧
    IsTopologicalBasis {s : Set X | IsClopen s} ∧ StronglyZeroDimensional X ∧ WeaklyOrderable X ∧
      HasSelection (finiteFamily X 2) ∧ ∃ Z : Set X, Z.Nonempty ∧ IsClosed Z ∧ DiscreteTopology Z ∧ ¬ WeakSelectionsExtend Z := by
  have hw := weaklyOrderable_of_injective continuous_val injective_val
  have : Nonempty Sp := ⟨Sp.node 0 0⟩
  exact ⟨Sp, inferInstance, inferInstance, inferInstance, inferInstance, isTopologicalBasis_clopen, stronglyZeroDimensional, hw,
    hasSelection_of_weaklyOrderable hw, Z, ⟨_, ⟨√2, irrational_sqrt_two⟩, rfl⟩, isClosed_Z, inferInstance, not_extend⟩

/-- **The answer to Question 7 is no.** -/
theorem question_7 : ¬ ∀ (X : Type) [TopologicalSpace X] [T2Space X], IsTopologicalBasis {s : Set X | IsClopen s} →
    StronglyZeroDimensional X → WeaklyOrderable X →
      ∀ Z : Set X, Z.Nonempty → IsClosed Z → DiscreteTopology Z → WeakSelectionsExtend Z := by
  intro h
  obtain ⟨X, _, _, -, -, h1, h2, h3, -, Z, h0, h4, h5, h6⟩ := exists_space
  exact h6 (h X h1 h2 h3 Z h0 h4 h5)

end CountingSelections

#print axioms CountingSelections.exists_space
#print axioms CountingSelections.question_7
