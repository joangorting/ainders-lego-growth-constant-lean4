/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Fekete
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace LegoMu

/-- Every valid building has at least one brick in its bottom layer; translating & rotating
so that a bottom-layer brick lands at `Brick.base` produces an equivalent building lying in `z ≥ 0`
and containing `Brick.base`. -/
lemma exists_equiv_with_base {B : Finset Brick} (hB : ValidBuilding B) :
    ∃ B' : Finset Brick, EquivBuilding B B' ∧ ValidBuilding B' ∧
      Brick.base ∈ B' ∧ (∀ b ∈ B', 0 ≤ b.z) := by
  obtain ⟨b₀, hb₀⟩ := botLayer_nonempty B hB.1
  have hb₀_mem : b₀ ∈ B := (Finset.mem_filter.mp hb₀).1
  have hb₀_min : ∀ b ∈ B, b₀.z ≤ b.z := by
    intro b hb
    have hspec := (Finset.mem_filter.mp hb₀).2
    rw [hspec]
    exact Finset.min'_le (B.image (·.z)) b.z (Finset.mem_image_of_mem _ hb)
  -- Rotate by 90° if b₀.orient = true so orientation becomes false, then translate to (0,0,0)
  let r : Fin 4 := if b₀.orient then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let b₁ : Brick := Brick.rot90^[r.val] b₀
  have hb₁_o : b₁.orient = false := by
    dsimp [b₁, r]
    cases h : b₀.orient <;> simp [Brick.rot90, h]
  let dx : ℤ := -b₁.x
  let dy : ℤ := -b₁.y
  let dz : ℤ := -b₁.z
  let B' := B.image (fun b => Brick.translate dx dy dz (Brick.rot90^[r.val] b))
  have heq : EquivBuilding B B' := ⟨r, dx, dy, dz, rfl⟩
  refine ⟨B', heq, hB.of_equiv heq, ?_, ?_⟩
  · rw [Finset.mem_image]
    refine ⟨b₀, hb₀_mem, ?_⟩
    change Brick.translate (-b₁.x) (-b₁.y) (-b₁.z) b₁ = Brick.base
    rcases b₁ with ⟨x1, y1, z1, o1⟩
    simp only at hb₁_o; subst hb₁_o
    simp [Brick.translate, Brick.base]
  · intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    have hza : b₀.z ≤ a.z := hb₀_min a ha
    have hzrot : ∀ (k : ℕ) (u : Brick), (Brick.rot90^[k] u).z = u.z := by
      intro k; induction k with
      | zero => intro u; rfl
      | succ k ih => intro u; rw [Function.iterate_succ_apply', Brick.rot90]; exact ih u
    simp only [Brick.translate, dz, b₁, hzrot]
    omega

/-- `buildingClasses n` is finite for every `n`. -/
lemma finite_buildingClasses (n : ℕ) : (buildingClasses n).Finite := by
  -- Every class has a representative inside `(brickBox n).powerset`!
  let S := (brickBox n).powerset
  have hsub : buildingClasses n ⊆ (fun B => {B' | EquivBuilding B B'}) '' (S : Set (Finset Brick)) := by
    rintro C ⟨B, hB, hcard, rfl⟩
    obtain ⟨B', heq, hB', hbase, _⟩ := exists_equiv_with_base hB
    refine ⟨B', ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powerset]
      intro b hb
      have hd := hB'.coord_bound hbase hb
      rw [← heq.card_eq, hcard] at hd
      simp only [Brick.base, sub_zero] at hd
      exact mem_brickBox hd.1 hd.2.1 hd.2.2
    · ext X
      exact ⟨fun h => heq.trans h, fun h => heq.symm.trans h⟩
  exact (S.finite_toSet.image _).subset hsub

/-- `rootedCount 1 = 1`: the only rooted 1-brick building is `{Brick.base}`. -/
lemma rootedCount_one : rootedCount 1 = 1 := by
  have hset : {B : Finset Brick | IsRootedBuilding B ∧ B.card = 1} = {{Brick.base}} := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hR, hc⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
      have hb : Brick.base ∈ ({x} : Finset Brick) := hR.2.1
      rw [Finset.mem_singleton] at hb
      rw [hb]
    · rintro rfl
      refine ⟨⟨⟨Finset.singleton_nonempty _, ?_, ?_⟩, Finset.mem_singleton_self _, ?_, ?_⟩, Finset.card_singleton _⟩
      · intro a ha b hb hab
        rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab
      · intro a ha b hb
        rw [Finset.mem_singleton] at ha hb; rw [ha, hb]
      · intro b hb; rw [Finset.mem_singleton] at hb; subst hb; simp [Brick.base]
      · intro b hb _; exact Finset.mem_singleton.mp hb
  rw [rootedCount, hset, Set.ncard_singleton]

/-- Every `rootedCount n ≥ 1` for `n ≥ 1` (by supermultiplicativity from `rootedCount 1 = 1`). -/
lemma rootedCount_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rootedCount n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [rootedCount_one]
    | succ m =>
      have h1 : 1 ≤ rootedCount (m + 1) := ih (by omega)
      have h2 : rootedCount (m + 1) * rootedCount 1 ≤ rootedCount (m + 1 + 1) :=
        rootedCount_supermul (by omega) (by omega)
      rw [rootedCount_one, mul_one] at h2
      omega

/-- Durhuus–Eilers Lemma 2.2 (left inequality): `a(n - 1) ≤ aₙ` for `n ≥ 2`.
Each equivalence class of `(n-1)`-brick buildings maps injectively to a rooted `n`-brick
building by picking a canonical representative with `base ∈ B'`, shifting it up by `z + 1`,
and attaching `Brick.base` underneath at `z = 0`. -/
lemma legoCount_pred_le_rootedCount {n : ℕ} (hn : 2 ≤ n) :
    legoCount (n - 1) ≤ rootedCount n := by
  let S₁ := buildingClasses (n - 1)
  let S₂ := {B : Finset Brick | IsRootedBuilding B ∧ B.card = n}
  have hfin₁ : S₁.Finite := finite_buildingClasses (n - 1)
  have hfin₂ : S₂.Finite := finite_rootedBuildings n
  -- For each class C ∈ S₁, choose a representative B' with base ∈ B' and all z ≥ 0
  have hex : ∀ C : S₁, ∃ B' : Finset Brick, ValidBuilding B' ∧ B'.card = n - 1 ∧
      C.1 = {X | EquivBuilding B' X} ∧ Brick.base ∈ B' ∧ (∀ b ∈ B', 0 ≤ b.z) := by
    rintro ⟨C, B, hB, hcard, rfl⟩
    obtain ⟨B', heq, hB', hbase, hz⟩ := exists_equiv_with_base hB
    refine ⟨B', hB', heq.card_eq ▸ hcard, ?_, hbase, hz⟩
    ext X; exact ⟨fun h => heq.symm.trans h, fun h => heq.trans h⟩
  let rep : S₁ → Finset Brick := fun C => Classical.choose (hex C)
  let f : S₁ → Finset Brick := fun C => insert Brick.base ((rep C).image (Brick.translate 0 0 1))
  have hf_mem : ∀ C : S₁, f C ∈ S₂ := by
    intro C
    have hs := Classical.choose_spec (hex C)
    set B' := rep C
    rcases hs with ⟨hB', hcard', _, hbase', hz'⟩
    have hnotmem : Brick.base ∉ B'.image (Brick.translate 0 0 1) := by
      intro h
      rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩
      have h1 : (Brick.translate 0 0 1 a).z = Brick.base.z := congrArg Brick.z heq
      have h2 := hz' a ha
      simp [Brick.translate, Brick.base] at h1; omega
    have hsh_valid : ValidBuilding (B'.image (Brick.translate 0 0 1)) :=
      hB'.image_of_rigid _ (Brick.translate_injective 0 0 1)
        (Brick.disjoint3D_translate 0 0 1) (Brick.adjacent_translate 0 0 1)
    have hbase_adj : Brick.adjacent Brick.base (Brick.translate 0 0 1 Brick.base) := by
      refine ⟨Or.inl (by simp [Brick.translate, Brick.base]), ?_⟩
      simp [Brick.overlapXY, Brick.translate, Brick.base, Brick.lx, Brick.ly]
    refine ⟨⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, Finset.mem_insert_self _ _, ?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rcases Finset.mem_image.mp hb' with ⟨x, hx, rfl⟩
        left; have := hz' x hx; simp [Brick.translate, Brick.base]; omega
      · rcases Finset.mem_image.mp ha' with ⟨x, hx, rfl⟩
        left; have := hz' x hx; simp [Brick.translate, Brick.base]; omega
      · exact hsh_valid.2.1 a ha' b hb' hab
    · let B := insert Brick.base (B'.image (Brick.translate 0 0 1))
      have hsub : ∀ u v,
          Relation.ReflTransGen (fun x y => x ∈ B'.image (Brick.translate 0 0 1) ∧ y ∈ B'.image (Brick.translate 0 0 1) ∧ Brick.adjacent x y) u v →
          Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Brick.adjacent x y) u v :=
        fun u v hp => Relation.ReflTransGen.mono
          (fun _ _ h => ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2.1, h.2.2⟩) u v hp
      have hb1 : Brick.translate 0 0 1 Brick.base ∈ B'.image (Brick.translate 0 0 1) :=
        Finset.mem_image_of_mem _ hbase'
      have hbr1 : Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Brick.adjacent x y) Brick.base (Brick.translate 0 0 1 Brick.base) :=
        Relation.ReflTransGen.single ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hb1, hbase_adj⟩
      have hbr2 : Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Brick.adjacent x y) (Brick.translate 0 0 1 Brick.base) Brick.base :=
        Relation.ReflTransGen.single ⟨Finset.mem_insert_of_mem hb1, Finset.mem_insert_self _ _, Brick.adjacent_symm hbase_adj⟩
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Relation.ReflTransGen.refl
      · exact hbr1.trans (hsub _ b (hsh_valid.2.2 _ hb1 b hb'))
      · exact (hsub a _ (hsh_valid.2.2 a ha' _ hb1)).trans hbr2
      · exact hsub a b (hsh_valid.2.2 a ha' b hb')
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · simp [Brick.base]
      · rcases Finset.mem_image.mp hb' with ⟨x, hx, rfl⟩
        have := hz' x hx; simp [Brick.translate]; omega
    · intro b hb hbz
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rcases Finset.mem_image.mp hb' with ⟨x, hx, rfl⟩
        have := hz' x hx; simp [Brick.translate] at hbz; omega
    · rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ (Brick.translate_injective 0 0 1), hcard']
      omega
  have hf_inj : Function.Injective f := by
    intro C₁ C₂ heq
    have hs₁ := Classical.choose_spec (hex C₁)
    have hs₂ := Classical.choose_spec (hex C₂)
    set B₁ := rep C₁
    set B₂ := rep C₂
    have hnot₁ : Brick.base ∉ B₁.image (Brick.translate 0 0 1) := by
      intro h; rcases Finset.mem_image.mp h with ⟨a, ha, h'⟩
      have h1 := congrArg Brick.z h'; have h2 := hs₁.2.2.2.2 a ha; simp [Brick.translate, Brick.base] at h1; omega
    have hnot₂ : Brick.base ∉ B₂.image (Brick.translate 0 0 1) := by
      intro h; rcases Finset.mem_image.mp h with ⟨a, ha, h'⟩
      have h1 := congrArg Brick.z h'; have h2 := hs₂.2.2.2.2 a ha; simp [Brick.translate, Brick.base] at h1; omega
    have himg : B₁.image (Brick.translate 0 0 1) = B₂.image (Brick.translate 0 0 1) := by
      have h := congrArg (fun s => s.erase Brick.base) heq
      dsimp only [f] at h
      change (insert Brick.base (B₁.image (Brick.translate 0 0 1))).erase Brick.base =
        (insert Brick.base (B₂.image (Brick.translate 0 0 1))).erase Brick.base at h
      rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at h
    have hB : B₁ = B₂ := by
      ext x
      have h1 : Brick.translate 0 0 1 x ∈ B₁.image (Brick.translate 0 0 1) ↔ x ∈ B₁ :=
        ⟨fun h => by rcases Finset.mem_image.mp h with ⟨c, hc, he⟩; exact (Brick.translate_injective 0 0 1 he) ▸ hc,
         Finset.mem_image_of_mem _⟩
      have h2 : Brick.translate 0 0 1 x ∈ B₂.image (Brick.translate 0 0 1) ↔ x ∈ B₂ :=
        ⟨fun h => by rcases Finset.mem_image.mp h with ⟨c, hc, he⟩; exact (Brick.translate_injective 0 0 1 he) ▸ hc,
         Finset.mem_image_of_mem _⟩
      rw [← h1, ← h2, himg]
    apply Subtype.ext
    have h1 := hs₁.2.2.1; have h2 := hs₂.2.2.1
    change C₁.1 = {X | EquivBuilding B₁ X} at h1
    change C₂.1 = {X | EquivBuilding B₂ X} at h2
    rw [h1, h2, hB]
  have : Finite S₁ := hfin₁.to_subtype
  have : Finite S₂ := hfin₂.to_subtype
  let g : S₁ → S₂ := fun C => ⟨f C, hf_mem C⟩
  have hg_inj : Function.Injective g := fun a b h => hf_inj (congrArg Subtype.val h)
  have hle := Nat.card_le_card_of_injective g hg_inj
  simpa [legoCount, rootedCount, S₁, S₂, Set.ncard_def] using hle

/-- Durhuus–Eilers Lemma 2.2 (right inequality): `aₙ ≤ 4 * a(n)`.
Two equivalent rooted buildings must map `Brick.base` to `Brick.base` (since `Brick.base` is the
unique brick at minimum `z = 0`), so the translation `(dx, dy, dz)` is uniquely determined by the
rotation `r ∈ Fin 4`! Hence each class in `buildingClasses n` contains at most `4` rooted buildings! -/
lemma rootedCount_le_four_mul_legoCount (n : ℕ) :
    rootedCount n ≤ 4 * legoCount n := by
  classical
  let S₁ := {B : Finset Brick | IsRootedBuilding B ∧ B.card = n}
  let S₂ := buildingClasses n
  have hfin₁ : S₁.Finite := finite_rootedBuildings n
  have hfin₂ : S₂.Finite := finite_buildingClasses n
  -- Map each rooted building B to (class(B), r) where B = rot90^[r] (rep(class(B))) shifted?
  -- Even simpler: pick for each class C ∈ S₂ containing at least one rooted building a fixed rooted rep B₀ ∈ C!
  -- Wait: for ANY B ∈ S₁, its class C = {X | EquivBuilding B X} is in S₂, and if B₀ ∈ S₁ is the chosen
  -- rooted rep of C, then EquivBuilding B₀ B gives SOME r ∈ Fin 4 and (dx, dy, dz) with B = img(r, dx, dy, dz)(B₀).
  -- Because B₀ and B BOTH have unique z=0 brick Brick.base and all bricks z ≥ 0,
  -- img(r, dx, dy, dz) MUST send Brick.base to Brick.base, uniquely determining (dx, dy, dz) from r!
  -- Thus B ↦ (class(B), r) : S₁ → S₂ × Fin 4 is INJECTIVE!!
  have hclass_mem : ∀ B : S₁, {X | EquivBuilding B.1 X} ∈ S₂ :=
    fun ⟨B, hR, hc⟩ => ⟨B, hR.1, hc, rfl⟩
  let cls : S₁ → S₂ := fun B => ⟨{X | EquivBuilding B.1 X}, hclass_mem B⟩
  -- For each C ∈ S₂ that has a preimage in S₁, pick a fixed B₀ ∈ S₁ with cls B₀ = C
  have hrep_ex : ∀ B : S₁, ∃ B₀ : S₁, cls B₀ = cls B := fun B => ⟨B, rfl⟩
  let rep0 : S₂ → Option S₁ := fun C =>
    if h : ∃ B : S₁, cls B = C then some (Classical.choose h) else none
  have hrep0_eq : ∀ B : S₁, ∃ B₀ : S₁, rep0 (cls B) = some B₀ ∧ EquivBuilding B₀.1 B.1 := by
    intro B
    have hex : ∃ B' : S₁, cls B' = cls B := ⟨B, rfl⟩
    refine ⟨Classical.choose hex, by dsimp [rep0]; split_ifs; rfl, ?_⟩
    have hceq : cls (Classical.choose hex) = cls B := Classical.choose_spec hex
    have hset : {X | EquivBuilding (Classical.choose hex).1 X} = {X | EquivBuilding B.1 X} :=
      congrArg Subtype.val hceq
    have hmem : B.1 ∈ {X | EquivBuilding B.1 X} := EquivBuilding.refl B.1
    rw [← hset] at hmem
    exact hmem
  let f : S₁ → S₂ × Fin 4 := fun B =>
    let h := hrep0_eq B
    let r := Classical.choose (Classical.choose_spec h).2
    (cls B, r)
  have hf_inj : Function.Injective f := by
    intro A B hfeq
    have hcls : cls A = cls B := congrArg Prod.fst hfeq
    have hr_eq : (f A).2 = (f B).2 := congrArg Prod.snd hfeq
    -- Both A and B are obtained from the SAME B₀ with the SAME rotation r!
    set hA := hrep0_eq A
    set hB := hrep0_eq B
    set B₀A := Classical.choose hA
    set B₀B := Classical.choose hB
    have hB₀ : B₀A = B₀B := by
      have h1 : rep0 (cls A) = some B₀A := (Classical.choose_spec hA).1
      have h2 : rep0 (cls B) = some B₀B := (Classical.choose_spec hB).1
      have h12 : rep0 (cls A) = rep0 (cls B) := congrArg rep0 hcls
      rw [h1, h2] at h12
      exact Option.some.inj h12
    -- Extract the translations (dxA, dyA, dzA) and (dxB, dyB, dzB)
    have htrA := Classical.choose_spec (Classical.choose_spec hA).2
    have htrB := Classical.choose_spec (Classical.choose_spec hB).2
    rcases htrA with ⟨dxA, dyA, dzA, heqA⟩
    rcases htrB with ⟨dxB, dyB, dzB, heqB⟩
    set rA := Classical.choose (Classical.choose_spec hA).2
    set rB := Classical.choose (Classical.choose_spec hB).2
    have hrAB : rA = rB := hr_eq
    -- Helper: if B₀, X are rooted and X = image(trans(dx,dy,dz) ∘ rot90^[r])(B₀), then
    -- trans(dx,dy,dz)(rot90^[r] base) = base!
    have hbase_fix : ∀ (U V : Finset Brick) (r : Fin 4) (dx dy dz : ℤ),
        IsRootedBuilding U → IsRootedBuilding V →
        V = U.image (fun b => Brick.translate dx dy dz (Brick.rot90^[r.val] b)) →
        Brick.translate dx dy dz (Brick.rot90^[r.val] Brick.base) = Brick.base := by
      intro U V r dx dy dz hU hV hVU
      have hzrot : ∀ (k : ℕ) (u : Brick), (Brick.rot90^[k] u).z = u.z := by
        intro k; induction k with
        | zero => intro u; rfl
        | succ k ih => intro u; rw [Function.iterate_succ_apply', Brick.rot90]; exact ih u
      -- First show dz = 0:
      have hdz : dz = 0 := by
        have h1 : Brick.translate dx dy dz (Brick.rot90^[r.val] Brick.base) ∈ V := by
          rw [hVU]; exact Finset.mem_image_of_mem _ hU.2.1
        have h1z : 0 ≤ (Brick.translate dx dy dz (Brick.rot90^[r.val] Brick.base)).z := hV.2.2.1 _ h1
        simp only [Brick.translate, hzrot, Brick.base] at h1z
        have h2 : Brick.base ∈ V := hV.2.1
        rw [hVU] at h2
        rcases Finset.mem_image.mp h2 with ⟨u, hu, hu_eq⟩
        have h2z := congrArg Brick.z hu_eq
        simp only [Brick.translate, hzrot, Brick.base] at h2z
        have huz := hU.2.2.1 u hu
        omega
      have hmem : Brick.translate dx dy dz (Brick.rot90^[r.val] Brick.base) ∈ V := by
        rw [hVU]; exact Finset.mem_image_of_mem _ hU.2.1
      apply hV.2.2.2 _ hmem
      simp [Brick.translate, hzrot, Brick.base, hdz]
    have hfixA := hbase_fix B₀A.1 A.1 rA dxA dyA dzA B₀A.2.1 A.2.1 heqA
    have hfixB := hbase_fix B₀B.1 B.1 rB dxB dyB dzB B₀B.2.1 B.2.1 heqB
    have heqB' : B.1 = B₀A.1.image (fun b => Brick.translate dxB dyB dzB (Brick.rot90^[rA.val] b)) := by
      rw [hB₀, hrAB]; exact heqB
    have hfixB' : Brick.translate dxB dyB dzB (Brick.rot90^[rA.val] Brick.base) = Brick.base := by
      rw [hrAB]; exact hfixB
    -- Since translate dxA dyA dzA (rot90^[rA] base) = base = translate dxB dyB dzB (rot90^[rA] base),
    -- (dxA, dyA, dzA) = (dxB, dyB, dzB)!
    have htrans_eq : dxA = dxB ∧ dyA = dyB ∧ dzA = dzB := by
      have h := hfixA.trans hfixB'.symm
      have hx := congrArg Brick.x h
      have hy := congrArg Brick.y h
      have hz := congrArg Brick.z h
      simp only [Brick.translate] at hx hy hz
      exact ⟨by omega, by omega, by omega⟩
    rcases htrans_eq with ⟨rfl, rfl, rfl⟩
    apply Subtype.ext
    rw [heqA, heqB']
  have : Finite S₁ := hfin₁.to_subtype
  have : Finite S₂ := hfin₂.to_subtype
  have hle := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_prod, Nat.card_fin] at hle
  rw [mul_comm] at hle
  simpa [rootedCount, legoCount, S₁, S₂, Set.ncard_def] using hle

/-- Fekete's lemma for `rootedCount` and `legoCount`: given any exponential upper bound
`rootedCount n ≤ C * λ ^ n` for all `n ≥ 1`, both `(rootedCount n : ℝ)^(1/n)` and
`(legoCount n : ℝ)^(1/n)` converge to `legoMu = sSup {aₙ^{1/n}}`, and `legoMu ≤ λ`. -/
theorem tendsto_legoMu_of_exp_ub {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hub : ∀ n : ℕ, 1 ≤ n → (rootedCount n : ℝ) ≤ C * lam ^ n) :
    legoMu ≤ lam ∧
    Filter.Tendsto (fun n : ℕ => (rootedCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) ∧
    Filter.Tendsto (fun n : ℕ => (legoCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) := by
  -- Define `f : ℕ → ℝ` by `f 0 = 0`, `f n = -Real.log (rootedCount n)` for `n ≥ 1`.
  -- Supermultiplicativity `aₘ · aₙ ≤ a_{m+n}` implies `f` is Subadditive!
  let f : ℕ → ℝ := fun n => if n = 0 then 0 else -Real.log (rootedCount n : ℝ)
  have hf_sub : Subadditive f := by
    intro m n
    by_cases hm : m = 0
    · subst hm; simp [f]
    · by_cases hn : n = 0
      · subst hn; simp [f]
      · have hmn : m + n ≠ 0 := by omega
        simp only [f, hm, hn, hmn, ↓reduceIte]
        have hmpos : (0 : ℝ) < (rootedCount m : ℝ) := by exact_mod_cast rootedCount_pos (by omega)
        have hnpos : (0 : ℝ) < (rootedCount n : ℝ) := by exact_mod_cast rootedCount_pos (by omega)
        have hsm : (rootedCount m : ℝ) * (rootedCount n : ℝ) ≤ (rootedCount (m + n) : ℝ) := by
          exact_mod_cast rootedCount_supermul (by omega) (by omega)
        have hlog : Real.log ((rootedCount m : ℝ) * (rootedCount n : ℝ)) ≤ Real.log (rootedCount (m + n) : ℝ) :=
          Real.log_le_log (mul_pos hmpos hnpos) hsm
        rw [Real.log_mul hmpos.ne' hnpos.ne'] at hlog
        linarith
  -- Bounded below: for n ≥ 1, `f n / n ≥ -(log C / n + log lam) ≥ -(|log C| + log lam)`
  have hf_bdd : BddBelow (Set.range (fun n : ℕ => f n / (n : ℝ))) := by
    refine ⟨min 0 (-(|Real.log C| + Real.log lam)), ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp [f]
    | succ k =>
      have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by linarith
      have hrc_pos : (0 : ℝ) < (rootedCount (k + 1) : ℝ) := by
        exact_mod_cast rootedCount_pos (Nat.succ_pos k)
      have h1 : (rootedCount (k + 1) : ℝ) ≤ C * lam ^ (k + 1) := hub (k + 1) (Nat.succ_pos k)
      have hlog : Real.log (rootedCount (k + 1) : ℝ) ≤ Real.log C + (k + 1 : ℝ) * Real.log lam := by
        calc Real.log (rootedCount (k + 1) : ℝ)
            ≤ Real.log (C * lam ^ (k + 1)) := Real.log_le_log hrc_pos h1
          _ = Real.log C + Real.log (lam ^ (k + 1)) := Real.log_mul hC.ne' (pow_pos hlam _).ne'
          _ = Real.log C + (k + 1 : ℝ) * Real.log lam := by rw [Real.log_pow]; push_cast; ring
      have hdiv : Real.log (rootedCount (k + 1) : ℝ) / (k + 1 : ℝ) ≤ |Real.log C| + Real.log lam := by
        rw [div_le_iff₀ hkpos]
        have hC1 : Real.log C ≤ |Real.log C| := le_abs_self _
        have hC2 : |Real.log C| ≤ |Real.log C| * (k + 1 : ℝ) := by
          nlinarith [abs_nonneg (Real.log C)]
        nlinarith
      have hne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [f, hne, ↓reduceIte, neg_div, Nat.cast_add, Nat.cast_one]
      exact le_trans (min_le_right _ _) (by linarith)
  have htend_f : Filter.Tendsto (fun n : ℕ => f n / (n : ℝ)) Filter.atTop (nhds hf_sub.lim) :=
    hf_sub.tendsto_lim hf_bdd
  -- Show `Real.exp (-hf_sub.lim) = legoMu`!
  -- First, for every n ≥ 1, `hf_sub.lim ≤ f n / n = -log(aₙ)/n`, so `aₙ^{1/n} ≤ exp(-hf_sub.lim)`.
  have hlim_le : ∀ n : ℕ, 1 ≤ n → (rootedCount n : ℝ) ^ (1 / (n : ℝ)) ≤ Real.exp (-hf_sub.lim) := by
    intro n hn
    have hne : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrc_pos : (0 : ℝ) < (rootedCount n : ℝ) := by exact_mod_cast rootedCount_pos hn
    have h1 : hf_sub.lim ≤ f n / (n : ℝ) := hf_sub.lim_le_div hf_bdd hne
    simp only [f, hne, ↓reduceIte, neg_div] at h1
    have h2 : Real.log (rootedCount n : ℝ) / (n : ℝ) ≤ -hf_sub.lim := by linarith
    calc (rootedCount n : ℝ) ^ (1 / (n : ℝ))
        = Real.exp (Real.log (rootedCount n : ℝ) * (1 / (n : ℝ))) := by
          rw [Real.rpow_def_of_pos hrc_pos]
      _ = Real.exp (Real.log (rootedCount n : ℝ) / (n : ℝ)) := by ring_nf
      _ ≤ Real.exp (-hf_sub.lim) := Real.exp_le_exp.mpr h2
  -- Second, `(rootedCount n : ℝ)^(1/n) → Real.exp (-hf_sub.lim)`!
  have htend_rc : Filter.Tendsto (fun n : ℕ => (rootedCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop
      (nhds (Real.exp (-hf_sub.lim))) := by
    have hneg : Filter.Tendsto (fun n : ℕ => -(f n / (n : ℝ))) Filter.atTop (nhds (-hf_sub.lim)) :=
      htend_f.neg
    have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-(f n / (n : ℝ)))) Filter.atTop
        (nhds (Real.exp (-hf_sub.lim))) :=
      (Real.continuous_exp.tendsto _).comp hneg
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    have hrc_pos : (0 : ℝ) < (rootedCount n : ℝ) := by exact_mod_cast rootedCount_pos hn
    simp only [f, hne, ↓reduceIte, neg_div, neg_neg]
    rw [Real.rpow_def_of_pos hrc_pos]
    congr 1; ring
  -- Hence `legoMu = Real.exp (-hf_sub.lim)`!
  have hmu_eq : legoMu = Real.exp (-hf_sub.lim) := by
    unfold legoMu
    apply le_antisymm
    · apply csSup_le
      · exact ⟨(rootedCount 1 : ℝ) ^ (1 / ((1 : ℕ) : ℝ)), 1, le_refl 1, rfl⟩
      · rintro r ⟨n, hn, rfl⟩
        exact hlim_le n hn
    · -- Since `aₙ^{1/n} → exp(-lim)` and each `aₙ^{1/n} ≤ sSup S` (as S is bounded above by exp(-lim)),
      -- the limit is ≤ sSup S!
      have hbdd_S : BddAbove {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = (rootedCount n : ℝ) ^ (1 / (n : ℝ))} :=
        ⟨Real.exp (-hf_sub.lim), by rintro r ⟨n, hn, rfl⟩; exact hlim_le n hn⟩
      exact le_of_tendsto htend_rc (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact le_csSup hbdd_S ⟨n, hn, rfl⟩)
  -- Show `legoMu ≤ lam`: since `aₙ^{1/n} ≤ C^{1/n} * lam → 1 * lam = lam`!
  have hmu_le_lam : legoMu ≤ lam := by
    rw [hmu_eq]
    have htend_C : Filter.Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ)) * lam) Filter.atTop (nhds (1 * lam)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hCp : Filter.Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ))) Filter.atTop (nhds (C ^ (0 : ℝ))) :=
        ((Real.continuousAt_const_rpow hC.ne').tendsto).comp h0
      rw [Real.rpow_zero] at hCp
      exact hCp.mul_const lam
    rw [one_mul] at htend_C
    apply le_of_tendsto_of_tendsto htend_rc htend_C
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hrc_le : (rootedCount n : ℝ) ≤ C * lam ^ n := hub n hn
    have hnonneg : (0 : ℝ) ≤ (rootedCount n : ℝ) := Nat.cast_nonneg _
    calc (rootedCount n : ℝ) ^ (1 / (n : ℝ))
        ≤ (C * lam ^ n) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow hnonneg hrc_le (by positivity)
      _ = C ^ (1 / (n : ℝ)) * (lam ^ n) ^ (1 / (n : ℝ)) :=
          Real.mul_rpow hC.le (pow_nonneg hlam.le n)
      _ = C ^ (1 / (n : ℝ)) * lam := by
          congr 1
          rw [← Real.rpow_natCast lam n, ← Real.rpow_mul hlam.le]
          have : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
          rw [this, Real.rpow_one]
  -- Finally, squeeze `(legoCount n : ℝ)^{1/n} → legoMu` using `aₙ/4 ≤ a(n) ≤ a_{n+1}`!
  have htend_lc : Filter.Tendsto (fun n : ℕ => (legoCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) := by
    rw [← hmu_eq] at htend_rc
    have hmu_pos : 0 < legoMu := by rw [hmu_eq]; exact Real.exp_pos _
    -- Lower squeeze: `(1/4)^{1/n} * aₙ^{1/n} → 1 * legoMu = legoMu`
    have htend_lo : Filter.Tendsto (fun n : ℕ => ((1 / 4 : ℝ) ^ (1 / (n : ℝ))) * ((rootedCount n : ℝ) ^ (1 / (n : ℝ))))
        Filter.atTop (nhds legoMu) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h4 : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds ((1 / 4 : ℝ) ^ (0 : ℝ))) :=
        ((Real.continuousAt_const_rpow (by norm_num)).tendsto).comp h0
      rw [Real.rpow_zero] at h4
      simpa [one_mul] using h4.mul htend_rc
    -- Upper squeeze: `(a_{n+1}^{1/(n+1)})^{(n+1)/n} → legoMu ^ 1 = legoMu`
    have htend_hi : Filter.Tendsto (fun n : ℕ => ((rootedCount (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
        Filter.atTop (nhds legoMu) := by
      have hrc1 : Filter.Tendsto (fun n : ℕ => (rootedCount (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)))
          Filter.atTop (nhds legoMu) :=
        htend_rc.comp (Filter.tendsto_add_atTop_nat 1)
      have hrat : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h0
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        push_cast; field_simp
      have hp : Filter.Tendsto (fun n : ℕ =>
          ((rootedCount (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)))
          Filter.atTop (nhds (legoMu ^ (1 : ℝ))) :=
        Filter.Tendsto.rpow hrc1 hrat (Or.inl hmu_pos.ne')
      simpa [Real.rpow_one] using hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have h4 : (rootedCount n : ℝ) ≤ 4 * (legoCount n : ℝ) := by
        exact_mod_cast rootedCount_le_four_mul_legoCount n
      have hdiv : (1 / 4 : ℝ) * (rootedCount n : ℝ) ≤ (legoCount n : ℝ) := by linarith
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) hdiv (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hle : (legoCount n : ℝ) ≤ (rootedCount (n + 1) : ℝ) := by
        have h := legoCount_pred_le_rootedCount (n := n + 1) (by omega)
        simpa using (show (legoCount n : ℝ) ≤ (rootedCount (n + 1) : ℝ) by exact_mod_cast h)
      have h1 : (legoCount n : ℝ) ^ (1 / (n : ℝ)) ≤ (rootedCount (n + 1) : ℝ) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      have h2 : (rootedCount (n + 1) : ℝ) ^ (1 / (n : ℝ)) =
          ((rootedCount (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      linarith
  exact ⟨hmu_le_lam, hmu_eq ▸ htend_rc, htend_lc⟩

/-- Clean lower-bound transfer lemma: if `legoMu` is the limit of `aₙ^{1/n}` and for every `h ≥ 1`
there exists `n` with `h ≤ n ≤ K * h + C₀` and `c / (K * h + C₀) * lam ^ n ≤ rootedCount n`
(for fixed constants `c > 0, lam > 0, K ≥ 1`), then `lam ≤ legoMu`! -/
lemma le_legoMu_of_pigeonhole {c lam : ℝ} {K C₀ : ℕ}
    (hc : 0 < c) (_hlam : 0 < lam) (_hK : 1 ≤ K)
    (htend : Filter.Tendsto (fun n : ℕ => (rootedCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu))
    (hstep : ∀ h : ℕ, 1 ≤ h → ∃ n : ℕ, h ≤ n ∧ n ≤ K * h + C₀ ∧
      c / ((K * h + C₀ : ℕ) : ℝ) * lam ^ n ≤ (rootedCount n : ℝ)) :
    lam ≤ legoMu := by
  by_contra hlt
  push Not at hlt
  -- Choose ε = (lam - legoMu) / 2 > 0; eventually `aₙ^{1/n} < legoMu + ε = (lam + legoMu)/2 < lam`!
  set θ := (lam + legoMu) / 2
  have hθ_gt : legoMu < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < lam := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by
    have hmu_nn : 0 ≤ legoMu := ge_of_tendsto' htend (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  have hev : ∀ᶠ n in Filter.atTop, (rootedCount n : ℝ) ^ (1 / (n : ℝ)) < θ :=
    htend.eventually (gt_mem_nhds hθ_gt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  -- For all `h ≥ max N₀ 1`, we get `n ∈ [h, K*h+C₀]` with `c / (K*h+C₀) * lam^n ≤ aₙ < θ^n`,
  -- hence `(lam / θ)^h ≤ (lam / θ)^n < (K*h + C₀) / c` — impossible for large `h` since `lam / θ > 1`!
  have hratio_gt : 1 < lam / θ := (one_lt_div hθ_pos).mpr hθ_lt
  set δ := lam / θ - 1
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  -- By binomial inequality `(1 + δ)^h ≥ 1 + h*δ + h*(h-1)/2 * δ^2`, quadratic beats linear `(K*h + C₀)/c`!
  -- Even simpler: pick `h` large enough directly using `Nat.exists_lt_pow` or quadratic lower bound on `(1+δ)^h`!
  have hquad : ∀ h : ℕ, 2 ≤ h → (h : ℝ) * ((h - 1 : ℕ) : ℝ) / 2 * δ ^ 2 ≤ (1 + δ) ^ h := by
    intro h hh
    have h0 : 0 ≤ δ := hδ_pos.le
    induction h with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          have : (2 : ℝ) * (1 : ℝ) / 2 * δ ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith [sq_nonneg δ]
          simpa using this
        | succ r =>
          have ih' : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / 2 * δ ^ 2 ≤ (1 + δ) ^ (r + 2) := by
            have := ih (by omega)
            have hsub : r + 1 + 1 - 1 = r + 1 := by omega
            rw [hsub] at this
            exact this
          have h1 : 1 + ((r + 2 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (r + 2) :=
            one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (r + 2)
          have hsub2 : r + 1 + 1 + 1 - 1 = r + 2 := by omega
          rw [hsub2]
          change ((r + 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) / 2 * δ ^ 2 ≤ (1 + δ) ^ (r + 3)
          rw [pow_succ (1 + δ)]
          have hB : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / 2 * δ ^ 2 + (1 + ((r + 2 : ℕ) : ℝ) * δ) * δ ≤
              (1 + δ) ^ (r + 2) * (1 + δ) := by
            nlinarith
          have hC : ((r + 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) / 2 * δ ^ 2 ≤
              ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) / 2 * δ ^ 2 + (1 + ((r + 2 : ℕ) : ℝ) * δ) * δ := by
            push_cast; nlinarith [sq_nonneg δ]
          linarith
  -- Pick `h` large enough that `h ≥ max N₀ 2` and `(K*h + C₀) / c < h * (h - 1) / 2 * δ^2`!
  obtain ⟨H, hH⟩ := exists_nat_gt (2 * ((K : ℝ) + (C₀ : ℝ)) / (c * δ ^ 2) + 2)
  let h := max (max N₀ 2) H
  have hh_ge_N : N₀ ≤ h := le_trans (le_max_left _ _) (le_max_left _ _)
  have hh_ge_2 : 2 ≤ h := le_trans (le_max_right _ _) (le_max_left _ _)
  have hh_ge_H : H ≤ h := le_max_right _ _
  obtain ⟨n, hhn, hn_ub, hrc_lb⟩ := hstep h (by omega)
  have hn_ge_N : N₀ ≤ n := le_trans hh_ge_N hhn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrc_ub_rpow : (rootedCount n : ℝ) ^ (1 / (n : ℝ)) < θ := hN₀ n hn_ge_N
  have hrc_ub : (rootedCount n : ℝ) < θ ^ n := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hrc_ub_rpow hn_pos
    rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hn_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at h1
    exact h1
  have hKH_pos : (0 : ℝ) < ((K * h + C₀ : ℕ) : ℝ) := by
    have : 0 < K * h + C₀ := by nlinarith
    exact_mod_cast this
  have hcomb : c / ((K * h + C₀ : ℕ) : ℝ) * lam ^ n < θ ^ n := lt_of_le_of_lt hrc_lb hrc_ub
  have hdiv_pow : (lam / θ) ^ n < ((K * h + C₀ : ℕ) : ℝ) / c := by
    rw [div_pow, div_lt_div_iff₀ (pow_pos hθ_pos n) hc]
    have := (mul_lt_mul_iff_left₀ hKH_pos).mpr hcomb
    field_simp [hKH_pos.ne'] at this
    linarith
  have hpow_mono : (lam / θ) ^ h ≤ (lam / θ) ^ n :=
    pow_le_pow_right₀ hratio_gt.le hhn
  have h1d : (1 + δ) ^ h = (lam / θ) ^ h := by dsimp [δ]; ring_nf
  have hq := hquad h hh_ge_2
  rw [h1d] at hq
  have hlt_lin : (h : ℝ) * ((h - 1 : ℕ) : ℝ) / 2 * δ ^ 2 < ((K * h + C₀ : ℕ) : ℝ) / c :=
    lt_of_le_of_lt (le_trans hq hpow_mono) hdiv_pow
  -- Contradict `hlt_lin` using `h ≥ H > 2*(K + C₀)/(c*δ^2) + 2`!
  have hh_gt : 2 * ((K : ℝ) + (C₀ : ℝ)) / (c * δ ^ 2) + 2 < (h : ℝ) :=
    lt_of_lt_of_le hH (by exact_mod_cast hh_ge_H)
  have hm1 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  rw [hm1] at hlt_lin
  have hlin_ub : ((K * h + C₀ : ℕ) : ℝ) ≤ ((K : ℝ) + (C₀ : ℝ)) * (h : ℝ) := by
    push_cast
    have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
    nlinarith
  have hcd_pos : 0 < c * δ ^ 2 := mul_pos hc (sq_pos_of_pos hδ_pos)
  have hhm1_gt : 2 * ((K : ℝ) + (C₀ : ℝ)) / (c * δ ^ 2) < (h : ℝ) - 1 := by linarith
  have hkey : 2 * ((K : ℝ) + (C₀ : ℝ)) < ((h : ℝ) - 1) * (c * δ ^ 2) :=
    (div_lt_iff₀ hcd_pos).mp hhm1_gt
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hmul : 2 * ((K : ℝ) + (C₀ : ℝ)) * (h : ℝ) < (h : ℝ) * ((h : ℝ) - 1) * (c * δ ^ 2) := by
    nlinarith
  have hlt2 : (h : ℝ) * ((h : ℝ) - 1) * (c * δ ^ 2) < 2 * ((K * h + C₀ : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hc).mp hlt_lin
    linarith
  nlinarith

end LegoMu
