/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.SmallCountsCore
public import LegoMu.SmallCountsData
public import LegoMu.SmallCountsCheck_0
public import LegoMu.SmallCountsCheck_1
public import LegoMu.SmallCountsCheck_2
public import LegoMu.SmallCountsCheck_3
public import LegoMu.SmallCountsCheck_4
public import LegoMu.SmallCountsCheck_5
public import LegoMu.SmallCountsCheck_6
public import LegoMu.SmallCountsCheck_7
public import LegoMu.SmallCountsCheck_8
public import LegoMu.SmallCountsCheck_9
public import LegoMu.SmallCountsCheck_10
public import LegoMu.SmallCountsCheck_11
public import LegoMu.SmallCountsCheck_12
public import LegoMu.SmallCountsCheck_13
public import LegoMu.SmallCountsCheck_14
public import LegoMu.SmallCountsCheck_15

@[expose] public section

namespace LegoMu.SmallCounts

def canon1Shapes : List (List Brick) := [[⟨0, 0, 0, false⟩]]

lemma check_c1 : checkCanonReps 1 canon1Shapes = true := by decide +kernel
lemma sum_orb_c1 : (canon1Shapes.map orbitSizeL).sum = 2 := by decide +kernel
lemma sum_w2_all : (canon1Shapes.map (fun L => orbitSizeL L * extWeightL 2 false L)).sum = 184 := by decide +kernel
lemma sum_w2_fix2 : (canon1Shapes.map (fun L => orbitSizeL L * extWeightL 2 true L)).sum = 8 := by decide +kernel

lemma check_c2 : checkCanonReps 2 canon2Shapes = true := by decide +kernel
lemma sum_orb_c2 : (canon2Shapes.map orbitSizeL).sum = 92 := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma sum_w3_all : (canon2Shapes.map (fun L => orbitSizeL L * extWeightL 6 false L)).sum = 36912 := by decide +kernel
set_option maxHeartbeats 4000000 in
lemma sum_w3_fix2 : (canon2Shapes.map (fun L => orbitSizeL L * extWeightL 6 true L)).sum = 528 := by decide +kernel

lemma check_lex_c3 : checkStrictLex canon3Shapes = true := by decide +kernel

lemma check_c3 : checkCanonReps 3 canon3Shapes = true := by
  unfold checkCanonReps
  rw [check_lex_c3, Bool.true_and]
  unfold canon3Shapes
  simp only [List.all_append, check_c3_0, check_c3_1, check_c3_2, check_c3_3, check_c3_4, check_c3_5, check_c3_6, check_c3_7, check_c3_8, check_c3_9, check_c3_10, check_c3_11, check_c3_12, check_c3_13, check_c3_14, check_c3_15, Bool.and_self]

lemma sum_orb_c3 : (canon3Shapes.map orbitSizeL).sum = 6152 := by
  unfold canon3Shapes
  simp only [List.map_append, List.sum_append, sum_orb_c3_0, sum_orb_c3_1, sum_orb_c3_2, sum_orb_c3_3, sum_orb_c3_4, sum_orb_c3_5, sum_orb_c3_6, sum_orb_c3_7, sum_orb_c3_8, sum_orb_c3_9, sum_orb_c3_10, sum_orb_c3_11, sum_orb_c3_12, sum_orb_c3_13, sum_orb_c3_14, sum_orb_c3_15]

lemma sum_w4_all : (canon3Shapes.map (fun L => orbitSizeL L * extWeightL 12 false L)).sum = 5735400 := by
  unfold canon3Shapes
  simp only [List.map_append, List.sum_append, sum_w4_all_0, sum_w4_all_1, sum_w4_all_2, sum_w4_all_3, sum_w4_all_4, sum_w4_all_5, sum_w4_all_6, sum_w4_all_7, sum_w4_all_8, sum_w4_all_9, sum_w4_all_10, sum_w4_all_11, sum_w4_all_12, sum_w4_all_13, sum_w4_all_14, sum_w4_all_15]

lemma sum_w4_fix2 : (canon3Shapes.map (fun L => orbitSizeL L * extWeightL 12 true L)).sum = 4440 := by
  unfold canon3Shapes
  simp only [List.map_append, List.sum_append, sum_w4_fix2_0, sum_w4_fix2_1, sum_w4_fix2_2, sum_w4_fix2_3, sum_w4_fix2_4, sum_w4_fix2_5, sum_w4_fix2_6, sum_w4_fix2_7, sum_w4_fix2_8, sum_w4_fix2_9, sum_w4_fix2_10, sum_w4_fix2_11, sum_w4_fix2_12, sum_w4_fix2_13, sum_w4_fix2_14, sum_w4_fix2_15]

private lemma card_normFinset_one : (normFinset 1).card = 2 := by
  have hsub : normFinset 1 ⊆ {({⟨0, 0, 0, false⟩} : Finset Brick), ({⟨0, 0, 0, true⟩} : Finset Brick)} := by
    intro B hB
    obtain ⟨hV, hcard, hnorm⟩ := mem_normFinset.mp hB
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard
    have htr : transNorm {b} = {b.translate (-b.x) (-b.y) (-b.z)} := by
      unfold transNorm; simp
    rw [htr] at hnorm
    have hbe : b.translate (-b.x) (-b.y) (-b.z) = b := Finset.singleton_injective hnorm
    have h0 : b.x = 0 ∧ b.y = 0 ∧ b.z = 0 := by
      have hx := congrArg Brick.x hbe; have hy := congrArg Brick.y hbe; have hz := congrArg Brick.z hbe; simp only [Brick.translate] at hx hy hz; omega
    rcases b with ⟨bx, by_, bz, bo⟩
    rcases h0 with ⟨rfl, rfl, rfl⟩
    cases bo <;> simp
  have hmem0 : ({⟨0, 0, 0, false⟩} : Finset Brick) ∈ normFinset 1 := by
    rw [mem_normFinset]
    refine ⟨⟨Finset.singleton_nonempty _, fun a ha b hb hne => by simp at ha hb; subst ha; subst hb; exact absurd rfl hne,
      fun a ha b hb => by simp at ha hb; subst ha; subst hb; exact Relation.ReflTransGen.refl⟩, by simp, ?_⟩
    unfold transNorm; simp [Brick.translate]
  have hmem1 : ({⟨0, 0, 0, true⟩} : Finset Brick) ∈ normFinset 1 := by
    rw [mem_normFinset]
    refine ⟨⟨Finset.singleton_nonempty _, fun a ha b hb hne => by simp at ha hb; subst ha; subst hb; exact absurd rfl hne,
      fun a ha b hb => by simp at ha hb; subst ha; subst hb; exact Relation.ReflTransGen.refl⟩, by simp, ?_⟩
    unfold transNorm; simp [Brick.translate]
  have hsup : {({⟨0, 0, 0, false⟩} : Finset Brick), ({⟨0, 0, 0, true⟩} : Finset Brick)} ⊆ normFinset 1 := by
    intro B hB; simp at hB; rcases hB with rfl | rfl <;> assumption
  rw [Finset.Subset.antisymm hsub hsup]
  rw [Finset.card_pair]; decide

private lemma card_fix2_one : ((normFinset 1).filter (fun B => actC4 2 B = B)).card = 2 := by
  have hall : (normFinset 1).filter (fun B => actC4 2 B = B) = normFinset 1 := by
    rw [Finset.filter_eq_self]
    intro B hB
    obtain ⟨_, hcard, hnorm⟩ := mem_normFinset.mp hB
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard
    have htr : transNorm {b} = {b.translate (-b.x) (-b.y) (-b.z)} := by
      unfold transNorm; simp
    rw [htr] at hnorm
    have hbe : b.translate (-b.x) (-b.y) (-b.z) = b := Finset.singleton_injective hnorm
    rcases b with ⟨bx, by_, bz, bo⟩
    have h0 : bx = 0 ∧ by_ = 0 ∧ bz = 0 := by have hx := congrArg Brick.x hbe; have hy := congrArg Brick.y hbe; have hz := congrArg Brick.z hbe; simp [Brick.translate] at hx hy hz; omega
    rcases h0 with ⟨rfl, rfl, rfl⟩
    unfold actC4 transNorm
    cases bo <;> simp [Brick.rot90, Brick.translate, Brick.ly]
  rw [hall, card_normFinset_one]

private lemma htr_fix2_lemma : ∀ dx dy dz B,
    (actC4 2 (B.image (Brick.translate dx dy dz)) = transNorm (B.image (Brick.translate dx dy dz))) ↔
      (actC4 2 B = transNorm B) := by
  intro dx dy dz B
  have hact : actC4 2 (B.image (Brick.translate dx dy dz)) = actC4 2 B := by
    unfold actC4
    have himg : (B.image (Brick.translate dx dy dz)).image (Brick.rot90^[2]) =
        (B.image (Brick.rot90^[2])).image (Brick.translate (-dx) (-dy) dz) := by
      simp only [Finset.image_image]; apply Finset.image_congr; intro b _
      simp only [Function.comp_apply, Function.iterate_succ_apply', Function.iterate_zero_apply, Brick.rot90_translate]
    change transNorm ((B.image (Brick.translate dx dy dz)).image (Brick.rot90^[2])) =
        transNorm (B.image (Brick.rot90^[2]))
    rw [himg, transNorm_translate]
  simp [hact, transNorm_translate]

private lemma card_normFinset_two_and_fix2 :
    (normFinset 2).card = 92 ∧ ((normFinset 2).filter (fun B => actC4 2 B = B)).card = 4 := by
  have h1 := weighted_leaf_step (n := 1) (K := 2) (by omega)
    (fun d h1 h2 => by interval_cases d <;> decide) (fun _ => True) (fun _ _ _ _ => Iff.rfl)
  have hs1 := orbit_sum_eq (n := 1) (K := 2) (by omega) false canon1Shapes check_c1
    (by rw [sum_orb_c1, card_normFinset_one])
  rw [sum_w2_all] at hs1
  have h1' : 2 * (normFinset 2).card = 184 := by
    have hf : (normFinset 2).filter (fun _ => True) = normFinset 2 := by simp
    rw [hf] at h1
    have heq : ∀ S, extWeight 2 (fun _ => True) S = extWeight 2 (fun B => false = false ∨ actC4 2 B = transNorm B) S := fun S => by
      unfold extWeight; apply Finset.sum_congr rfl; intro b _; simp
    rw [Finset.sum_congr rfl fun S _ => heq S] at h1; rw [h1, hs1]
  have h2 := weighted_leaf_step (n := 1) (K := 2) (by omega)
    (fun d h1 h2 => by interval_cases d <;> decide) (fun B => actC4 2 B = transNorm B) htr_fix2_lemma
  have hs2 := orbit_sum_eq (n := 1) (K := 2) (by omega) true canon1Shapes check_c1
    (by rw [sum_orb_c1, card_normFinset_one])
  rw [sum_w2_fix2] at hs2
  have h2' : 2 * ((normFinset 2).filter (fun B => actC4 2 B = B)).card = 8 := by
    have hfilt : (normFinset 2).filter (fun B => actC4 2 B = transNorm B) =
        (normFinset 2).filter (fun B => actC4 2 B = B) := by
      apply Finset.filter_congr; intro B hB; rw [(mem_normFinset.mp hB).2.2]
    rw [hfilt] at h2
    have heq : ∀ S, extWeight 2 (fun B => actC4 2 B = transNorm B) S =
        extWeight 2 (fun B => true = false ∨ actC4 2 B = transNorm B) S := fun S => by
      unfold extWeight; apply Finset.sum_congr rfl; intro b _; simp
    rw [Finset.sum_congr rfl fun S _ => heq S] at h2; rw [h2, hs2]
  exact ⟨by omega, by omega⟩

private lemma card_normFinset_three_and_fix2 :
    (normFinset 3).card = 6152 ∧ ((normFinset 3).filter (fun B => actC4 2 B = B)).card = 88 := by
  have h1 := weighted_leaf_step (n := 2) (K := 6) (by omega)
    (fun d h1 h2 => by interval_cases d <;> decide) (fun _ => True) (fun _ _ _ _ => Iff.rfl)
  have hs1 := orbit_sum_eq (n := 2) (K := 6) (by omega) false canon2Shapes check_c2
    (by rw [sum_orb_c2, card_normFinset_two_and_fix2.1])
  rw [sum_w3_all] at hs1
  have h1' : 6 * (normFinset 3).card = 36912 := by
    have hf : (normFinset 3).filter (fun _ => True) = normFinset 3 := by simp
    rw [hf] at h1
    have heq : ∀ S, extWeight 6 (fun _ => True) S = extWeight 6 (fun B => false = false ∨ actC4 2 B = transNorm B) S := fun S => by
      unfold extWeight; apply Finset.sum_congr rfl; intro b _; simp
    rw [Finset.sum_congr rfl fun S _ => heq S] at h1; rw [h1, hs1]
  have h2 := weighted_leaf_step (n := 2) (K := 6) (by omega)
    (fun d h1 h2 => by interval_cases d <;> decide) (fun B => actC4 2 B = transNorm B) htr_fix2_lemma
  have hs2 := orbit_sum_eq (n := 2) (K := 6) (by omega) true canon2Shapes check_c2
    (by rw [sum_orb_c2, card_normFinset_two_and_fix2.1])
  rw [sum_w3_fix2] at hs2
  have h2' : 6 * ((normFinset 3).filter (fun B => actC4 2 B = B)).card = 528 := by
    have hfilt : (normFinset 3).filter (fun B => actC4 2 B = transNorm B) =
        (normFinset 3).filter (fun B => actC4 2 B = B) := by
      apply Finset.filter_congr; intro B hB; rw [(mem_normFinset.mp hB).2.2]
    rw [hfilt] at h2
    have heq : ∀ S, extWeight 6 (fun B => actC4 2 B = transNorm B) S =
        extWeight 6 (fun B => true = false ∨ actC4 2 B = transNorm B) S := fun S => by
      unfold extWeight; apply Finset.sum_congr rfl; intro b _; simp
    rw [Finset.sum_congr rfl fun S _ => heq S] at h2; rw [h2, hs2]
  exact ⟨by omega, by omega⟩

private lemma card_normFinset_four_and_fix2 :
    (normFinset 4).card = 477950 ∧ ((normFinset 4).filter (fun B => actC4 2 B = B)).card = 370 := by
  have h1 := weighted_leaf_step (n := 3) (K := 12) (by omega)
    (fun d h1 h2 => by interval_cases d <;> decide) (fun _ => True) (fun _ _ _ _ => Iff.rfl)
  have hs1 := orbit_sum_eq (n := 3) (K := 12) (by omega) false canon3Shapes check_c3
    (by rw [sum_orb_c3, card_normFinset_three_and_fix2.1])
  rw [sum_w4_all] at hs1
  have h1' : 12 * (normFinset 4).card = 5735400 := by
    have hf : (normFinset 4).filter (fun _ => True) = normFinset 4 := by simp
    rw [hf] at h1
    have heq : ∀ S, extWeight 12 (fun _ => True) S = extWeight 12 (fun B => false = false ∨ actC4 2 B = transNorm B) S := fun S => by
      unfold extWeight; apply Finset.sum_congr rfl; intro b _; simp
    rw [Finset.sum_congr rfl fun S _ => heq S] at h1; rw [h1, hs1]
  have h2 := weighted_leaf_step (n := 3) (K := 12) (by omega)
    (fun d h1 h2 => by interval_cases d <;> decide) (fun B => actC4 2 B = transNorm B) htr_fix2_lemma
  have hs2 := orbit_sum_eq (n := 3) (K := 12) (by omega) true canon3Shapes check_c3
    (by rw [sum_orb_c3, card_normFinset_three_and_fix2.1])
  rw [sum_w4_fix2] at hs2
  have h2' : 12 * ((normFinset 4).filter (fun B => actC4 2 B = B)).card = 4440 := by
    have hfilt : (normFinset 4).filter (fun B => actC4 2 B = transNorm B) =
        (normFinset 4).filter (fun B => actC4 2 B = B) := by
      apply Finset.filter_congr; intro B hB; rw [(mem_normFinset.mp hB).2.2]
    rw [hfilt] at h2
    have heq : ∀ S, extWeight 12 (fun B => actC4 2 B = transNorm B) S =
        extWeight 12 (fun B => true = false ∨ actC4 2 B = transNorm B) S := fun S => by
      unfold extWeight; apply Finset.sum_congr rfl; intro b _; simp
    rw [Finset.sum_congr rfl fun S _ => heq S] at h2; rw [h2, hs2]
  exact ⟨by omega, by omega⟩

/-- Exact OEIS `A112389` count `a(1) = 1`. -/
theorem legoCount_one : legoCount 1 = 1 := by
  have h := burnside_le4 (n := 1) (by omega) (by omega)
  rw [card_normFinset_one, card_fix2_one] at h; omega

/-- Exact OEIS `A112389` count `a(2) = 24`. -/
theorem legoCount_two : legoCount 2 = 24 := by
  have h := burnside_le4 (n := 2) (by omega) (by omega)
  rw [card_normFinset_two_and_fix2.1, card_normFinset_two_and_fix2.2] at h; omega

/-- Exact OEIS `A112389` count `a(3) = 1560`. -/
theorem legoCount_three : legoCount 3 = 1560 := by
  have h := burnside_le4 (n := 3) (by omega) (by omega)
  rw [card_normFinset_three_and_fix2.1, card_normFinset_three_and_fix2.2] at h; omega

/-- Exact OEIS `A112389` count `a(4) = 119580`. -/
theorem legoCount_four : legoCount 4 = 119580 := by
  have h := burnside_le4 (n := 4) (by omega) (by omega)
  rw [card_normFinset_four_and_fix2.1, card_normFinset_four_and_fix2.2] at h; omega

end LegoMu.SmallCounts
