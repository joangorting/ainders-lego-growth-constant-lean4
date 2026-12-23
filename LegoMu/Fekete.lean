/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.Symmetry
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace LegoMu

/-- Coordinate step bound across a single contact edge: adjacent bricks satisfy
`|a.x - b.x| ≤ 3`, `|a.y - b.y| ≤ 3`, `|a.z - b.z| ≤ 1`. -/
lemma Brick.adjacent_dist {a b : Brick} (h : Brick.adjacent a b) :
    |a.x - b.x| ≤ 3 ∧ |a.y - b.y| ≤ 3 ∧ |a.z - b.z| ≤ 1 := by
  rcases h with ⟨hz, ho⟩
  rcases a with ⟨ax, ay, az, ao⟩
  rcases b with ⟨bx, by_, bz, bo⟩
  simp only at hz; rcases hz with h1 | h1 <;>
    cases ao <;> cases bo <;> simp [Brick.overlapXY, Brick.lx, Brick.ly] at ho <;>
    simp only [abs_le] <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- Every brick in a valid connected building `B` of size `n` containing `b₀` lies in the
finite box `|x - b₀.x| ≤ 3*n`, `|y - b₀.y| ≤ 3*n`, `|z - b₀.z| ≤ n`. -/
lemma ValidBuilding.coord_bound {B : Finset Brick} (hB : ValidBuilding B)
    {b₀ b : Brick} (hb₀ : b₀ ∈ B) (hb : b ∈ B) :
    |b.x - b₀.x| ≤ 3 * (B.card : ℤ) ∧
    |b.y - b₀.y| ≤ 3 * (B.card : ℤ) ∧
    |b.z - b₀.z| ≤ (B.card : ℤ) := by
  have hreach := hB.2.2 b₀ hb₀ b hb
  have hpath : ∃ l : List Brick, l.Nodup ∧ (∀ u ∈ l, u ∈ B) ∧
      l.IsChain (fun u v => Brick.adjacent u v) ∧
      l.head? = some b₀ ∧ l.getLast? = some b := by
    clear hb
    induction hreach with
    | refl =>
      exact ⟨[b₀], List.nodup_singleton b₀, fun u hu => by
        rw [List.mem_singleton] at hu; exact hu ▸ hb₀,
        List.isChain_singleton _, rfl, rfl⟩
    | @tail c d _ hcd ih =>
      rcases ih with ⟨l, hnodup, hmem, hchain, hhead, hlast⟩
      by_cases hd : d ∈ l
      · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hd
        refine ⟨l₁ ++ [d], ?_, ?_, ?_, ?_, ?_⟩
        · have hsub : (l₁ ++ [d]).Sublist (l₁ ++ d :: l₂) :=
            List.Sublist.append_left (List.Sublist.cons_cons d (List.nil_sublist l₂)) l₁
          exact hnodup.sublist hsub
        · intro u hu
          apply hmem
          simp only [List.mem_append, List.mem_singleton] at hu ⊢
          rcases hu with h1 | rfl
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_self ..)
        · have hch' : ((l₁ ++ [d]) ++ l₂).IsChain (fun u v => Brick.adjacent u v) := by
            simpa [List.append_assoc] using hchain
          exact (List.isChain_append.mp hch').1
        · cases l₁ with
          | nil => simpa using hhead
          | cons x xs => simpa using hhead
        · simp
      · refine ⟨l ++ [d], ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          exact ⟨hnodup, List.nodup_singleton d, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hd (h ▸ hx)⟩
        · intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with h1 | rfl
          · exact hmem u h1
          · exact hcd.2.1
        · rw [List.isChain_append]
          refine ⟨hchain, List.isChain_singleton d, ?_⟩
          intro x hx y hy
          rw [hlast] at hx; injection hx with hx; subst hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
          exact hcd.2.2
        · cases l with
          | nil => simp at hhead
          | cons x xs => simpa using hhead
        · simp
  rcases hpath with ⟨l, hnodup, hmem, hchain, hhead, hlast⟩
  have hlen : l.length ≤ B.card := by
    have hsub : l.toFinset ⊆ B := fun u hu => hmem u (List.mem_toFinset.mp hu)
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ B.card := Finset.card_le_card hsub
  have hdist : ∀ (xs : List Brick) (u v : Brick),
      xs.IsChain (fun p q => Brick.adjacent p q) →
      xs.head? = some u → xs.getLast? = some v →
      |v.x - u.x| ≤ 3 * (xs.length : ℤ) ∧
      |v.y - u.y| ≤ 3 * (xs.length : ℤ) ∧
      |v.z - u.z| ≤ (xs.length : ℤ) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ h _; simp at h
    | cons a tl ih =>
      intro u v hch hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases tl with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
        simp
      | cons b rest =>
        have hadj : Brick.adjacent a b := (List.isChain_cons_cons.mp hch).1
        have hch' : (b :: rest).IsChain (fun p q => Brick.adjacent p q) := (List.isChain_cons_cons.mp hch).2
        have hl' : (b :: rest).getLast? = some v := by simpa using hl
        have h1 := Brick.adjacent_dist hadj
        have h2 := ih b v hch' rfl hl'
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, abs_le] at h1 h2 ⊢
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  have hd := hdist l b₀ b hchain hhead hlast
  have hlenZ : (l.length : ℤ) ≤ (B.card : ℤ) := Int.ofNat_le.mpr hlen
  simp only [abs_le] at hd ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- Finite bounding box of bricks within radius `R` around the origin. -/
def brickBox (R : ℕ) : Finset Brick :=
  ((Finset.Icc (-(3 * (R : ℤ))) (3 * (R : ℤ))) ×ˢ
   (Finset.Icc (-(3 * (R : ℤ))) (3 * (R : ℤ))) ×ˢ
   (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ
   ({false, true} : Finset Bool)).image
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩)

lemma mem_brickBox {R : ℕ} {b : Brick}
    (hx : |b.x| ≤ 3 * (R : ℤ)) (hy : |b.y| ≤ 3 * (R : ℤ)) (hz : |b.z| ≤ (R : ℤ)) :
    b ∈ brickBox R := by
  unfold brickBox
  rw [Finset.mem_image]
  refine ⟨(b.x, b.y, b.z, b.orient), ?_, by cases b; rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  simp only [abs_le] at hx hy hz
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
  cases b.orient <;> simp

lemma finite_rootedBuildings (n : ℕ) :
    {B : Finset Brick | IsRootedBuilding B ∧ B.card = n}.Finite := by
  apply Set.Finite.subset ((brickBox n).powerset.finite_toSet)
  intro B ⟨hR, hcard⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro b hb
  have hd := hR.1.coord_bound hR.2.1 hb
  rw [hcard] at hd
  simp only [Brick.base, sub_zero] at hd
  exact mem_brickBox hd.1 hd.2.1 hd.2.2

/-- Helper: top layer of a nonempty building is nonempty. -/
lemma topLayer_nonempty (B₁ : Finset Brick) (h₁ : B₁.Nonempty) :
    (B₁.filter (fun b => b.z = (B₁.image (·.z)).max' (h₁.image _))).Nonempty := by
  have hmem := Finset.max'_mem (B₁.image (·.z)) (h₁.image _)
  rcases Finset.mem_image.mp hmem with ⟨b, hb, hbz⟩
  exact ⟨b, Finset.mem_filter.mpr ⟨hb, hbz⟩⟩

/-- Helper: bottom layer of a nonempty building is nonempty. -/
lemma botLayer_nonempty (B₁ : Finset Brick) (h₁ : B₁.Nonempty) :
    (B₁.filter (fun b => b.z = (B₁.image (·.z)).min' (h₁.image _))).Nonempty := by
  have hmem := Finset.min'_mem (B₁.image (·.z)) (h₁.image _)
  rcases Finset.mem_image.mp hmem with ⟨b, hb, hbz⟩
  exact ⟨b, Finset.mem_filter.mpr ⟨hb, hbz⟩⟩

/-- Pick a canonical brick in the top layer of a nonempty building `B₁`. -/
noncomputable def stackTopBrick (B₁ : Finset Brick) (h₁ : B₁.Nonempty) : Brick :=
  Classical.choose (topLayer_nonempty B₁ h₁)

lemma stackTopBrick_mem {B₁ : Finset Brick} (h₁ : B₁.Nonempty) :
    stackTopBrick B₁ h₁ ∈ B₁ :=
  (Finset.mem_filter.mp (Classical.choose_spec (topLayer_nonempty B₁ h₁))).1

lemma stackTopBrick_z_max {B₁ : Finset Brick} (h₁ : B₁.Nonempty) {b : Brick} (hb : b ∈ B₁) :
    b.z ≤ (stackTopBrick B₁ h₁).z := by
  have hspec := (Finset.mem_filter.mp (Classical.choose_spec (topLayer_nonempty B₁ h₁))).2
  rw [show (stackTopBrick B₁ h₁).z = (B₁.image (·.z)).max' (h₁.image _) from hspec]
  exact Finset.le_max' (B₁.image (·.z)) b.z (Finset.mem_image_of_mem _ hb)

/-- Transform `B₂` so `Brick.base` lands directly flush on top of `t` (at `z = t.z + 1`). -/
def placeOnTop (t : Brick) (b : Brick) : Brick :=
  if t.orient then
    (Brick.rot90 b).translate (t.x + 2) t.y (t.z + 1)
  else
    b.translate t.x t.y (t.z + 1)

lemma placeOnTop_base (t : Brick) : placeOnTop t Brick.base = ⟨t.x, t.y, t.z + 1, t.orient⟩ := by
  rcases t with ⟨tx, ty, tz, tor⟩
  cases tor <;> simp [placeOnTop, Brick.base, Brick.rot90, Brick.translate, Brick.ly]

lemma placeOnTop_injective (t : Brick) : Function.Injective (placeOnTop t) := by
  unfold placeOnTop
  split_ifs
  · exact (Brick.translate_injective _ _ _).comp Brick.rot90_injective
  · exact Brick.translate_injective _ _ _

lemma placeOnTop_z (t b : Brick) : (placeOnTop t b).z = b.z + (t.z + 1) := by
  unfold placeOnTop
  split_ifs <;> simp [Brick.translate, Brick.rot90]

lemma placeOnTop_disjoint3D (t a b : Brick) :
    Brick.disjoint3D (placeOnTop t a) (placeOnTop t b) ↔ Brick.disjoint3D a b := by
  unfold placeOnTop
  split_ifs
  · rw [Brick.disjoint3D_translate, Brick.disjoint3D_rot90]
  · rw [Brick.disjoint3D_translate]

lemma placeOnTop_adjacent (t a b : Brick) :
    Brick.adjacent (placeOnTop t a) (placeOnTop t b) ↔ Brick.adjacent a b := by
  unfold placeOnTop
  split_ifs
  · rw [Brick.adjacent_translate, Brick.adjacent_rot90]
  · rw [Brick.adjacent_translate]

lemma adjacent_self_top (t : Brick) : Brick.adjacent t (placeOnTop t Brick.base) := by
  rw [placeOnTop_base]
  refine ⟨Or.inl rfl, ?_⟩
  rcases t with ⟨tx, ty, tz, tor⟩
  cases tor <;> simp [Brick.overlapXY, Brick.lx, Brick.ly]

/-- Durhuus–Eilers Proposition 2.3: supermultiplicativity `aₘ · aₙ ≤ a_{m+n}` for `m, n ≥ 1`. -/
theorem rootedCount_supermul {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    rootedCount m * rootedCount n ≤ rootedCount (m + n) := by
  let S₁ := {B : Finset Brick | IsRootedBuilding B ∧ B.card = m}
  let S₂ := {B : Finset Brick | IsRootedBuilding B ∧ B.card = n}
  let S₁₂ := {B : Finset Brick | IsRootedBuilding B ∧ B.card = m + n}
  have hfin₁ : S₁.Finite := finite_rootedBuildings m
  have hfin₂ : S₂.Finite := finite_rootedBuildings n
  have hfin₁₂ : S₁₂.Finite := finite_rootedBuildings (m + n)
  let f : S₁ × S₂ → Finset Brick := fun p =>
    let t := stackTopBrick p.1.1 p.1.2.1.1.1
    p.1.1 ∪ p.2.1.image (placeOnTop t)
  have hf_mem : ∀ p : S₁ × S₂, f p ∈ S₁₂ := by
    rintro ⟨⟨B₁, hR₁, hc₁⟩, ⟨B₂, hR₂, hc₂⟩⟩
    dsimp only [f]
    set t := stackTopBrick B₁ hR₁.1.1
    have ht_mem : t ∈ B₁ := stackTopBrick_mem hR₁.1.1
    have hdisj_sets : Disjoint B₁ (B₂.image (placeOnTop t)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rcases Finset.mem_image.mp hb2 with ⟨b₂, hb₂, rfl⟩
      have hz1 : (placeOnTop t b₂).z ≤ t.z := stackTopBrick_z_max hR₁.1.1 hb1
      have hz2 : 0 ≤ b₂.z := hR₂.2.2.1 b₂ hb₂
      rw [placeOnTop_z] at hz1
      omega
    have hB₂'_valid : ValidBuilding (B₂.image (placeOnTop t)) :=
      hR₂.1.image_of_rigid (placeOnTop t) (placeOnTop_injective t)
        (placeOnTop_disjoint3D t) (placeOnTop_adjacent t)
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · exact hR₁.1.1.mono Finset.subset_union_left
    · intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hR₁.1.2.1 a ha1 b hb1 hab
      · rcases Finset.mem_image.mp hb2 with ⟨b₂, hb₂, rfl⟩
        left
        have hz1 : a.z ≤ t.z := stackTopBrick_z_max hR₁.1.1 ha1
        have hz2 : 0 ≤ b₂.z := hR₂.2.2.1 b₂ hb₂
        rw [placeOnTop_z]; omega
      · rcases Finset.mem_image.mp ha2 with ⟨a₂, ha₂, rfl⟩
        left
        have hz1 : b.z ≤ t.z := stackTopBrick_z_max hR₁.1.1 hb1
        have hz2 : 0 ≤ a₂.z := hR₂.2.2.1 a₂ ha₂
        rw [placeOnTop_z]; omega
      · exact hB₂'_valid.2.1 a ha2 b hb2 hab
    · let B := B₁ ∪ B₂.image (placeOnTop t)
      have hsub1 : ∀ u v,
          Relation.ReflTransGen (fun x y => x ∈ B₁ ∧ y ∈ B₁ ∧ Brick.adjacent x y) u v →
          Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Brick.adjacent x y) u v :=
        fun u v hp => Relation.ReflTransGen.mono
          (fun _ _ h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩) u v hp
      have hsub2 : ∀ u v,
          Relation.ReflTransGen (fun x y => x ∈ B₂.image (placeOnTop t) ∧ y ∈ B₂.image (placeOnTop t) ∧ Brick.adjacent x y) u v →
          Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Brick.adjacent x y) u v :=
        fun u v hp => Relation.ReflTransGen.mono
          (fun _ _ h => ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩) u v hp
      have htb : placeOnTop t Brick.base ∈ B₂.image (placeOnTop t) :=
        Finset.mem_image_of_mem _ hR₂.2.1
      have hbridge1 : Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Brick.adjacent x y) t (placeOnTop t Brick.base) :=
        Relation.ReflTransGen.single ⟨Finset.mem_union_left _ ht_mem, Finset.mem_union_right _ htb, adjacent_self_top t⟩
      have hbridge2 : Relation.ReflTransGen (fun x y => x ∈ B ∧ y ∈ B ∧ Brick.adjacent x y) (placeOnTop t Brick.base) t :=
        Relation.ReflTransGen.single ⟨Finset.mem_union_right _ htb, Finset.mem_union_left _ ht_mem, Brick.adjacent_symm (adjacent_self_top t)⟩
      intro a ha b hb
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hsub1 a b (hR₁.1.2.2 a ha1 b hb1)
      · exact (hsub1 a t (hR₁.1.2.2 a ha1 t ht_mem)).trans
          (hbridge1.trans (hsub2 _ b (hB₂'_valid.2.2 _ htb b hb2)))
      · exact (hsub2 a _ (hB₂'_valid.2.2 a ha2 _ htb)).trans
          (hbridge2.trans (hsub1 t b (hR₁.1.2.2 t ht_mem b hb1)))
      · exact hsub2 a b (hB₂'_valid.2.2 a ha2 b hb2)
    · exact Finset.mem_union_left _ hR₁.2.1
    · intro b hb
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hR₁.2.2.1 b hb1
      · rcases Finset.mem_image.mp hb2 with ⟨b₂, hb₂, rfl⟩
        rw [placeOnTop_z]
        have := hR₁.2.2.1 t ht_mem
        have := hR₂.2.2.1 b₂ hb₂
        omega
    · intro b hb hbz
      rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hR₁.2.2.2 b hb1 hbz
      · rcases Finset.mem_image.mp hb2 with ⟨b₂, hb₂, rfl⟩
        rw [placeOnTop_z] at hbz
        have := hR₁.2.2.1 t ht_mem
        have := hR₂.2.2.1 b₂ hb₂
        omega
    · rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_image_of_injective _ (placeOnTop_injective t), hc₁, hc₂]
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨A₁, hRA₁, hcA₁⟩, ⟨A₂, hRA₂, hcA₂⟩⟩ ⟨⟨B₁, hRB₁, hcB₁⟩, ⟨B₂, hRB₂, hcB₂⟩⟩ hfeq
    dsimp only [f] at hfeq
    set tA := stackTopBrick A₁ hRA₁.1.1
    set tB := stackTopBrick B₁ hRB₁.1.1
    have htA_mem : tA ∈ A₁ := stackTopBrick_mem hRA₁.1.1
    have htB_mem : tB ∈ B₁ := stackTopBrick_mem hRB₁.1.1
    have hz_eq : tA.z = tB.z := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : A₁ ⊆ B₁ := by
          intro x hx
          have hxin : x ∈ B₁ ∪ B₂.image (placeOnTop tB) := hfeq ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hxin with h1 | h2
          · exact h1
          · rcases Finset.mem_image.mp h2 with ⟨b₂, hb₂, rfl⟩
            have h1 : (placeOnTop tB b₂).z ≤ tA.z := stackTopBrick_z_max hRA₁.1.1 hx
            have h2 := hRB₂.2.2.1 b₂ hb₂
            rw [placeOnTop_z] at h1; omega
        have htB_not : tB ∉ A₁ := fun h => by
          have : tB.z ≤ tA.z := stackTopBrick_z_max hRA₁.1.1 h; omega
        have hlt_card : A₁.card < B₁.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => htB_not (heq ▸ htB_mem)⟩)
        omega
      · have hsub : B₁ ⊆ A₁ := by
          intro x hx
          have hxin : x ∈ A₁ ∪ A₂.image (placeOnTop tA) := hfeq.symm ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hxin with h1 | h2
          · exact h1
          · rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, rfl⟩
            have h1 : (placeOnTop tA a₂).z ≤ tB.z := stackTopBrick_z_max hRB₁.1.1 hx
            have h2 := hRA₂.2.2.1 a₂ ha₂
            rw [placeOnTop_z] at h1; omega
        have htA_not : tA ∉ B₁ := fun h => by
          have : tA.z ≤ tB.z := stackTopBrick_z_max hRB₁.1.1 h; omega
        have hlt_card : B₁.card < A₁.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => htA_not (heq ▸ htA_mem)⟩)
        omega
    have hAB₁ : A₁ = B₁ := by
      ext x
      constructor
      · intro hx
        have hxin : x ∈ B₁ ∪ B₂.image (placeOnTop tB) := hfeq ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.mp hxin with h1 | h2
        · exact h1
        · rcases Finset.mem_image.mp h2 with ⟨b₂, hb₂, rfl⟩
          have h1 : (placeOnTop tB b₂).z ≤ tA.z := stackTopBrick_z_max hRA₁.1.1 hx
          have h2 := hRB₂.2.2.1 b₂ hb₂
          rw [placeOnTop_z] at h1; omega
      · intro hx
        have hxin : x ∈ A₁ ∪ A₂.image (placeOnTop tA) := hfeq.symm ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.mp hxin with h1 | h2
        · exact h1
        · rcases Finset.mem_image.mp h2 with ⟨a₂, ha₂, rfl⟩
          have h1 : (placeOnTop tA a₂).z ≤ tB.z := stackTopBrick_z_max hRB₁.1.1 hx
          have h2 := hRA₂.2.2.1 a₂ ha₂
          rw [placeOnTop_z] at h1; omega
    have ht_eq : tA = tB := by
      dsimp [tA, tB]
      congr 1
    have himg_eq : A₂.image (placeOnTop tA) = B₂.image (placeOnTop tA) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨a₂, ha₂, rfl⟩
        have hxin : placeOnTop tA a₂ ∈ B₁ ∪ B₂.image (placeOnTop tB) :=
          hfeq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha₂)
        rcases Finset.mem_union.mp hxin with h1 | h2
        · have h1z : (placeOnTop tA a₂).z ≤ tB.z := stackTopBrick_z_max hRB₁.1.1 h1
          have ha₂z := hRA₂.2.2.1 a₂ ha₂
          rw [placeOnTop_z] at h1z; omega
        · rwa [← ht_eq] at h2
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨b₂, hb₂, rfl⟩
        have hxin : placeOnTop tB b₂ ∈ A₁ ∪ A₂.image (placeOnTop tA) :=
          hfeq.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb₂)
        rw [← ht_eq] at hxin
        rcases Finset.mem_union.mp hxin with h1 | h2
        · have h1z : (placeOnTop tA b₂).z ≤ tA.z := stackTopBrick_z_max hRA₁.1.1 h1
          have hb₂z := hRB₂.2.2.1 b₂ hb₂
          rw [placeOnTop_z] at h1z; omega
        · exact h2
    have hAB₂ : A₂ = B₂ := by
      ext b
      have h1 : placeOnTop tA b ∈ A₂.image (placeOnTop tA) ↔ b ∈ A₂ :=
        ⟨fun h => by rcases Finset.mem_image.mp h with ⟨c, hc, heq⟩; exact (placeOnTop_injective tA heq) ▸ hc,
         Finset.mem_image_of_mem _⟩
      have h2 : placeOnTop tA b ∈ B₂.image (placeOnTop tA) ↔ b ∈ B₂ :=
        ⟨fun h => by rcases Finset.mem_image.mp h with ⟨c, hc, heq⟩; exact (placeOnTop_injective tA heq) ▸ hc,
         Finset.mem_image_of_mem _⟩
      rw [← h1, ← h2, himg_eq]
    exact Prod.ext (Subtype.ext hAB₁) (Subtype.ext hAB₂)
  have : Finite S₁ := hfin₁.to_subtype
  have : Finite S₂ := hfin₂.to_subtype
  have : Finite S₁₂ := hfin₁₂.to_subtype
  let g : S₁ × S₂ → S₁₂ := fun p => ⟨f p, hf_mem p⟩
  have hg_inj : Function.Injective g := fun p q h => hf_inj (congrArg Subtype.val h)
  have hcard_le : Nat.card (S₁ × S₂) ≤ Nat.card S₁₂ := Nat.card_le_card_of_injective g hg_inj
  rw [Nat.card_prod] at hcard_le
  simpa [rootedCount, S₁, S₂, S₁₂, Set.ncard_def] using hcard_le

end LegoMu
