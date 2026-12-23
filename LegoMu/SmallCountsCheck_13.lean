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
lemma check_c3_13 : canon3_13.all (fun L => (L.length == 3) && isValidL L && (transNormL L == L) && (canonD4Z2L L == L)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_13_0 : sumOrbExtPairL 12 canon3_13_0 = (88, 81568, 32) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_13_1 : sumOrbExtPairL 12 canon3_13_1 = (68, 57216, 44) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_13_2 : sumOrbExtPairL 12 canon3_13_2 = (76, 57952, 0) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
private lemma pair_c3_13_3 : sumOrbExtPairL 12 canon3_13_3 = (76, 64256, 0) := by
  decide +kernel

private lemma split_c3_13 :
    ((canon3_13.map orbitSizeL).sum,
     (canon3_13.map (fun L => orbitSizeL L * extWeightL 12 false L)).sum,
     (canon3_13.map (fun L => orbitSizeL L * extWeightL 12 true L)).sum) = (308, 260992, 76) := by
  have h0 := pair_c3_13_0; rw [sumOrbExtPairL_eq] at h0
  have h1 := pair_c3_13_1; rw [sumOrbExtPairL_eq] at h1
  have h2 := pair_c3_13_2; rw [sumOrbExtPairL_eq] at h2
  have h3 := pair_c3_13_3; rw [sumOrbExtPairL_eq] at h3
  rcases Prod.mk.inj h0 with ⟨h0a, h0bc⟩; rcases Prod.mk.inj h0bc with ⟨h0b, h0c⟩
  rcases Prod.mk.inj h1 with ⟨h1a, h1bc⟩; rcases Prod.mk.inj h1bc with ⟨h1b, h1c⟩
  rcases Prod.mk.inj h2 with ⟨h2a, h2bc⟩; rcases Prod.mk.inj h2bc with ⟨h2b, h2c⟩
  rcases Prod.mk.inj h3 with ⟨h3a, h3bc⟩; rcases Prod.mk.inj h3bc with ⟨h3b, h3c⟩
  unfold canon3_13
  simp only [List.map_append, List.sum_append, h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c]

lemma sum_orb_c3_13 : (canon3_13.map orbitSizeL).sum = 308 :=
  (Prod.mk.inj split_c3_13).1

lemma sum_w4_all_13 : (canon3_13.map (fun L => orbitSizeL L * extWeightL 12 false L)).sum = 260992 :=
  (Prod.mk.inj (Prod.mk.inj split_c3_13).2).1

lemma sum_w4_fix2_13 : (canon3_13.map (fun L => orbitSizeL L * extWeightL 12 true L)).sum = 76 :=
  (Prod.mk.inj (Prod.mk.inj split_c3_13).2).2

end LegoMu.SmallCounts
