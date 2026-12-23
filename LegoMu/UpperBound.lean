module

public import LegoMu.UBCert_0
public import LegoMu.UBCert_1
public import LegoMu.UBCert_2
public import LegoMu.UBCert_3
public import LegoMu.UBCert_4
public import LegoMu.UBCert_5
public import LegoMu.UBCert_6
public import LegoMu.UBCert_7
public import LegoMu.UBCert_8
public import LegoMu.UBCert_9
public import LegoMu.UBCert_10
public import LegoMu.UBCert_11
public import LegoMu.UBCert_12
public import LegoMu.UBCert_13
public import LegoMu.UBCert_14
public import LegoMu.UBCert_15

@[expose] public section

/-!
# Certified Upper Bound on the 2×4 LEGO Brick Growth Constant: `μ ≤ 418 / 3 = 139.3333...`
-/

namespace LegoMu

open LegoMu.UBCert

lemma all_gf_le (id : Fin N_FF) :
    gfInt ubCert4889 ⟨ffTpNat id.val, ffTpNat_lt id⟩ (ffMaskVal id.val) ≤ gfBoundVal id.val := by
  if h0 : id.val < 72 then exact gf_of_checkRangeFast gf_shard_0 (by omega) h0
  else
  if h1 : id.val < 144 then exact gf_of_checkRangeFast gf_shard_1 (by omega) h1
  else
  if h2 : id.val < 216 then exact gf_of_checkRangeFast gf_shard_2 (by omega) h2
  else
  if h3 : id.val < 288 then exact gf_of_checkRangeFast gf_shard_3 (by omega) h3
  else
  if h4 : id.val < 360 then exact gf_of_checkRangeFast gf_shard_4 (by omega) h4
  else
  if h5 : id.val < 432 then exact gf_of_checkRangeFast gf_shard_5 (by omega) h5
  else
  if h6 : id.val < 504 then exact gf_of_checkRangeFast gf_shard_6 (by omega) h6
  else
  if h7 : id.val < 576 then exact gf_of_checkRangeFast gf_shard_7 (by omega) h7
  else
  if h8 : id.val < 648 then exact gf_of_checkRangeFast gf_shard_8 (by omega) h8
  else
  if h9 : id.val < 720 then exact gf_of_checkRangeFast gf_shard_9 (by omega) h9
  else
  if h10 : id.val < 792 then exact gf_of_checkRangeFast gf_shard_10 (by omega) h10
  else
  if h11 : id.val < 864 then exact gf_of_checkRangeFast gf_shard_11 (by omega) h11
  else
  if h12 : id.val < 936 then exact gf_of_checkRangeFast gf_shard_12 (by omega) h12
  else
  if h13 : id.val < 1008 then exact gf_of_checkRangeFast gf_shard_13 (by omega) h13
  else
  if h14 : id.val < 1080 then exact gf_of_checkRangeFast gf_shard_14 (by omega) h14
  else
  exact gf_of_checkRangeFast gf_shard_15 (by omega) id.isLt

lemma all_gp_le (id : Fin N_PF) :
    gpInt ubCert4889 ⟨pfTpNat id.val, pfTpNat_lt id⟩ (pfMaskVal id.val) ≤ gpBoundVal id.val := by
  if h0 : id.val < 68 then exact gp_of_checkRangeFast gp_shard_0 (by omega) h0
  else
  if h1 : id.val < 136 then exact gp_of_checkRangeFast gp_shard_1 (by omega) h1
  else
  if h2 : id.val < 204 then exact gp_of_checkRangeFast gp_shard_2 (by omega) h2
  else
  if h3 : id.val < 272 then exact gp_of_checkRangeFast gp_shard_3 (by omega) h3
  else
  if h4 : id.val < 340 then exact gp_of_checkRangeFast gp_shard_4 (by omega) h4
  else
  if h5 : id.val < 408 then exact gp_of_checkRangeFast gp_shard_5 (by omega) h5
  else
  if h6 : id.val < 476 then exact gp_of_checkRangeFast gp_shard_6 (by omega) h6
  else
  if h7 : id.val < 544 then exact gp_of_checkRangeFast gp_shard_7 (by omega) h7
  else
  if h8 : id.val < 612 then exact gp_of_checkRangeFast gp_shard_8 (by omega) h8
  else
  if h9 : id.val < 680 then exact gp_of_checkRangeFast gp_shard_9 (by omega) h9
  else
  if h10 : id.val < 748 then exact gp_of_checkRangeFast gp_shard_10 (by omega) h10
  else
  if h11 : id.val < 816 then exact gp_of_checkRangeFast gp_shard_11 (by omega) h11
  else
  if h12 : id.val < 884 then exact gp_of_checkRangeFast gp_shard_12 (by omega) h12
  else
  if h13 : id.val < 952 then exact gp_of_checkRangeFast gp_shard_13 (by omega) h13
  else
  if h14 : id.val < 1020 then exact gp_of_checkRangeFast gp_shard_14 (by omega) h14
  else
  exact gp_of_checkRangeFast gp_shard_15 (by omega) id.isLt

lemma ubCert4889_ineq (s : Fin M_UB) :
    gfInt ubCert4889 (ubCert4889.stTp s) (ubCert4889.stFF s) *
      gpInt ubCert4889 (ubCert4889.stTp s) (ubCert4889.stPF s) * ubCert4889.lamDen ≤
    ubCert4889.lamNum * ubCert4889.stW s * ubCert4889.Q ^ 17 := by
  have h := all_state_prods_ok
  unfold checkAllStateProds at h
  rw [List.all_eq_true] at h
  have hs := h s (List.mem_finRange s)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨hfi, hpi⟩, hft⟩, hpt⟩, hprod⟩
  have hgf := all_gf_le ⟨stFFId s.val, hfi⟩
  have hgp := all_gp_le ⟨stPFId s.val, hpi⟩
  have htp_f : (⟨ffTpNat (stFFId s.val), ffTpNat_lt ⟨stFFId s.val, hfi⟩⟩ : Fin 46) = ubCert4889.stTp s :=
    Fin.ext hft
  have htp_p : (⟨pfTpNat (stPFId s.val), pfTpNat_lt ⟨stPFId s.val, hpi⟩⟩ : Fin 46) = ubCert4889.stTp s :=
    Fin.ext hpt
  rw [htp_f] at hgf
  rw [htp_p] at hgp
  have hmul : gfInt ubCert4889 (ubCert4889.stTp s) (ubCert4889.stFF s) *
      gpInt ubCert4889 (ubCert4889.stTp s) (ubCert4889.stPF s) ≤
      gfBoundVal (stFFId s.val) * gpBoundVal (stPFId s.val) :=
    Nat.mul_le_mul hgf hgp
  exact le_trans (Nat.mul_le_mul_right 3 hmul) hprod

/-- Certified Fekete convergence and upper bound `legoMu ≤ 418 / 3` (`139.3333...`). -/
theorem legoMu_tendsto_and_ub :
    Filter.Tendsto (fun n : ℕ => (legoCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) ∧
      legoMu ≤ (418 : ℝ) / 3 := by
  have h := legoMu_le_of_cert ubCert4889 ubCert4889_ineq
  simpa [certLam, ubCert4889] using h

end LegoMu
