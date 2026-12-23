/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import LegoMu.SmallCountsCore
public import LegoMu.SmallCountsData

@[expose] public section

namespace LegoMu.SmallCounts

set_option maxHeartbeats 8000000 in
lemma check_c3_15 : canon3_15.all (fun L => (L.length == 3) && isValidL L && (transNormL L == L) && (canonD4Z2L L == L)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_15_0 : sumOrbExtPairL 12 canon3_15_0 = (72, 55152, 68) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_15_1 : sumOrbExtPairL 12 canon3_15_1 = (68, 56448, 56) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_15_2 : sumOrbExtPairL 12 canon3_15_2 = (38, 28648, 220) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_15_3 : sumOrbExtPairL 12 canon3_15_3 = (46, 38064, 124) := by
  decide +kernel

private lemma split_c3_15 :
    ((canon3_15.map orbitSizeL).sum,
     (canon3_15.map (fun L => orbitSizeL L * extWeightL 12 false L)).sum,
     (canon3_15.map (fun L => orbitSizeL L * extWeightL 12 true L)).sum) = (224, 178312, 468) := by
  have h0 := pair_c3_15_0; rw [sumOrbExtPairL_eq] at h0
  have h1 := pair_c3_15_1; rw [sumOrbExtPairL_eq] at h1
  have h2 := pair_c3_15_2; rw [sumOrbExtPairL_eq] at h2
  have h3 := pair_c3_15_3; rw [sumOrbExtPairL_eq] at h3
  rcases Prod.mk.inj h0 with ⟨h0a, h0bc⟩; rcases Prod.mk.inj h0bc with ⟨h0b, h0c⟩
  rcases Prod.mk.inj h1 with ⟨h1a, h1bc⟩; rcases Prod.mk.inj h1bc with ⟨h1b, h1c⟩
  rcases Prod.mk.inj h2 with ⟨h2a, h2bc⟩; rcases Prod.mk.inj h2bc with ⟨h2b, h2c⟩
  rcases Prod.mk.inj h3 with ⟨h3a, h3bc⟩; rcases Prod.mk.inj h3bc with ⟨h3b, h3c⟩
  unfold canon3_15
  simp only [List.map_append, List.sum_append, h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c]

lemma sum_orb_c3_15 : (canon3_15.map orbitSizeL).sum = 224 :=
  (Prod.mk.inj split_c3_15).1

lemma sum_w4_all_15 : (canon3_15.map (fun L => orbitSizeL L * extWeightL 12 false L)).sum = 178312 :=
  (Prod.mk.inj (Prod.mk.inj split_c3_15).2).1

lemma sum_w4_fix2_15 : (canon3_15.map (fun L => orbitSizeL L * extWeightL 12 true L)).sum = 468 :=
  (Prod.mk.inj (Prod.mk.inj split_c3_15).2).2

end LegoMu.SmallCounts
