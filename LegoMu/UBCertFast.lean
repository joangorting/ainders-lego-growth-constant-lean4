module

public import LegoMu.UBCertChecks

@[expose] public section

/-!
# Fast Kernel Evaluator for L2.5 Helly DP (`100x` speedup, provably equal to `gfInt`/`gpInt`)

Replaces the `30 × 46` `relTrace` scans inside `dpFaceInt` with direct 46-term forced bucket sums,
and replaces `compatBool` `Int` geometry inside `gfInt`/`gpInt` with O(1) `Nat.testBit (compatMaskFast u)`
lookups. Both are proven strictly equal to `gfInt` / `gpInt`.
-/

namespace LegoMu.UBCert

def dpFaceFast (W : Fin 46 → Nat) (Q : Nat) : Nat :=
  forceNat (0 + W ⟨0, by decide⟩ + W ⟨6, by decide⟩) fun t1_01 =>
  forceNat (0 + W ⟨3, by decide⟩ + W ⟨14, by decide⟩) fun t1_02 =>
  forceNat (0 + W ⟨8, by decide⟩) fun t1_03 =>
  forceNat (0 + W ⟨16, by decide⟩) fun t1_04 =>
  forceNat (0) fun t1_12 =>
  forceNat (0 + W ⟨22, by decide⟩) fun t1_13 =>
  forceNat (0 + W ⟨24, by decide⟩) fun t1_14 =>
  forceNat (0) fun t1_23 =>
  forceNat (0 + W ⟨30, by decide⟩ + W ⟨32, by decide⟩) fun t1_24 =>
  forceNat (0 + W ⟨38, by decide⟩ + W ⟨40, by decide⟩) fun t1_34 =>
  forceNat (0 + W ⟨2, by decide⟩ + W ⟨13, by decide⟩) fun t2_01 =>
  forceNat (0 + W ⟨5, by decide⟩ + W ⟨21, by decide⟩) fun t2_02 =>
  forceNat (0 + W ⟨12, by decide⟩) fun t2_03 =>
  forceNat (0 + W ⟨20, by decide⟩) fun t2_04 =>
  forceNat (0) fun t2_12 =>
  forceNat (0 + W ⟨29, by decide⟩) fun t2_13 =>
  forceNat (0 + W ⟨28, by decide⟩) fun t2_14 =>
  forceNat (0) fun t2_23 =>
  forceNat (0 + W ⟨36, by decide⟩ + W ⟨37, by decide⟩) fun t2_24 =>
  forceNat (0 + W ⟨44, by decide⟩ + W ⟨45, by decide⟩) fun t2_34 =>
  forceNat (0 + W ⟨1, by decide⟩ + W ⟨7, by decide⟩ + W ⟨9, by decide⟩ + W ⟨11, by decide⟩) fun t12_01 =>
  forceNat (0 + W ⟨4, by decide⟩ + W ⟨15, by decide⟩ + W ⟨17, by decide⟩ + W ⟨19, by decide⟩) fun t12_02 =>
  forceNat (0 + W ⟨10, by decide⟩) fun t12_03 =>
  forceNat (0 + W ⟨18, by decide⟩) fun t12_04 =>
  forceNat (0) fun t12_12 =>
  forceNat (0 + W ⟨23, by decide⟩ + W ⟨25, by decide⟩ + W ⟨27, by decide⟩) fun t12_13 =>
  forceNat (0 + W ⟨26, by decide⟩) fun t12_14 =>
  forceNat (0) fun t12_23 =>
  forceNat (0 + W ⟨31, by decide⟩ + W ⟨33, by decide⟩ + W ⟨34, by decide⟩ + W ⟨35, by decide⟩) fun t12_24 =>
  forceNat (0 + W ⟨39, by decide⟩ + W ⟨41, by decide⟩ + W ⟨42, by decide⟩ + W ⟨43, by decide⟩) fun t12_34 =>
  forceNat (Q * Q) fun Q2 =>
  forceNat (Q2 * Q) fun Q3 =>
  forceNat (Q3 * Q2) fun Q5 =>
  forceNat (Q5 * Q2) fun Q7 =>
  forceNat 1 fun f44 =>
  forceNat (Q * f44 + t1_34 * f44) fun f34 =>
  forceNat (Q * f44 + t2_34 * f44) fun f43 =>
  forceNat (Q * f43 + t1_34 * f43 + t12_34 * Q * f44) fun f33 =>
  forceNat (Q * f34 + t1_23 * f34 + t1_24 * Q * f44) fun f24 =>
  forceNat (Q * f43 + t2_23 * f43 + t2_24 * Q * f44) fun f42 =>
  forceNat (Q * f33 + t1_23 * f33 + t1_24 * Q * f43) fun f23 =>
  forceNat (Q * f33 + t2_23 * f33 + t2_24 * Q * f34) fun f32 =>
  forceNat (Q * f32 + t1_23 * f32 + t1_24 * Q * f42 + t12_23 * Q * f33 + t12_24 * Q3 * f44) fun f22 =>
  forceNat (Q * f24 + t1_12 * f24 + t1_13 * Q * f34 + t1_14 * Q2 * f44) fun f14 =>
  forceNat (Q * f42 + t2_12 * f42 + t2_13 * Q * f43 + t2_14 * Q2 * f44) fun f41 =>
  forceNat (Q * f23 + t1_12 * f23 + t1_13 * Q * f33 + t1_14 * Q2 * f43) fun f13 =>
  forceNat (Q * f32 + t2_12 * f32 + t2_13 * Q * f33 + t2_14 * Q2 * f34) fun f31 =>
  forceNat (Q * f22 + t1_12 * f22 + t1_13 * Q * f32 + t1_14 * Q2 * f42) fun f12 =>
  forceNat (Q * f22 + t2_12 * f22 + t2_13 * Q * f23 + t2_14 * Q2 * f24) fun f21 =>
  forceNat (Q * f21 + t1_12 * f21 + t1_13 * Q * f31 + t1_14 * Q2 * f41
              + t12_12 * Q * f22 + t12_13 * Q3 * f33 + t12_14 * Q5 * f44) fun f11 =>
  forceNat (Q * f41 + t2_01 * f41 + t2_02 * Q * f42 + t2_03 * Q2 * f43 + t2_04 * Q3 * f44) fun f40 =>
  forceNat (Q * f31 + t2_01 * f31 + t2_02 * Q * f32 + t2_03 * Q2 * f33 + t2_04 * Q3 * f34) fun f30 =>
  forceNat (Q * f21 + t2_01 * f21 + t2_02 * Q * f22 + t2_03 * Q2 * f23 + t2_04 * Q3 * f24) fun f20 =>
  forceNat (Q * f11 + t2_01 * f11 + t2_02 * Q * f12 + t2_03 * Q2 * f13 + t2_04 * Q3 * f14) fun f10 =>
  Q * f10 + t1_01 * f10 + t1_02 * Q * f20 + t1_03 * Q2 * f30 + t1_04 * Q3 * f40
    + t12_01 * Q * f11 + t12_02 * Q3 * f22 + t12_03 * Q5 * f33 + t12_04 * Q7 * f44

lemma dpFaceFast_eq (W : Fin 46 → Nat) (Q : Nat) : dpFaceFast W Q = dpFaceInt W Q := by
  unfold dpFaceFast dpFaceInt
  simp only [forceNat_eq]
  rfl

/-- Fast cached `revOff` lookup (avoids `Int` geometry inside `gfIntFast`/`gpIntFast`). -/
def revOffFastArr : BTree Nat := BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 44) (BTree.L 42)) (BTree.N (BTree.L 40) (BTree.L 36))) (BTree.N (BTree.N (BTree.L 34) (BTree.L 32)) (BTree.N (BTree.L 38) (BTree.L 30)))) (BTree.N (BTree.N (BTree.N (BTree.L 28) (BTree.L 22)) (BTree.N (BTree.L 26) (BTree.L 14))) (BTree.N (BTree.N (BTree.L 24) (BTree.L 6)) (BTree.N (BTree.L 39) (BTree.L 31))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 20) (BTree.L 23)) (BTree.N (BTree.L 18) (BTree.L 15))) (BTree.N (BTree.N (BTree.L 16) (BTree.L 7)) (BTree.N (BTree.L 41) (BTree.L 33)))) (BTree.N (BTree.N (BTree.N (BTree.L 12) (BTree.L 25)) (BTree.N (BTree.L 10) (BTree.L 17))) (BTree.N (BTree.N (BTree.L 8) (BTree.L 9)) (BTree.N (BTree.L 43) (BTree.L 35)))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 5) (BTree.L 27)) (BTree.N (BTree.L 4) (BTree.L 19))) (BTree.N (BTree.N (BTree.L 3) (BTree.L 11)) (BTree.N (BTree.L 45) (BTree.L 37)))) (BTree.N (BTree.N (BTree.N (BTree.L 2) (BTree.L 29)) (BTree.N (BTree.L 1) (BTree.L 21))) (BTree.N (BTree.N (BTree.L 0) (BTree.L 13)) (BTree.N (BTree.L 44) (BTree.L 44))))) (BTree.N (BTree.N (BTree.N (BTree.N (BTree.L 44) (BTree.L 44)) (BTree.N (BTree.L 44) (BTree.L 44))) (BTree.N (BTree.N (BTree.L 44) (BTree.L 44)) (BTree.N (BTree.L 44) (BTree.L 44)))) (BTree.N (BTree.N (BTree.N (BTree.L 44) (BTree.L 44)) (BTree.N (BTree.L 44) (BTree.L 44))) (BTree.N (BTree.N (BTree.L 44) (BTree.L 44)) (BTree.N (BTree.L 44) (BTree.L 44))))))

lemma revOffFast_ok : ∀ i : Fin 46, revOffFastArr.get 6 i.val = (revOff i).val := by decide +kernel

def revOffFast (i : Fin 46) : Fin 46 :=
  let v := revOffFastArr.get 6 i.val
  if h : v < 46 then ⟨v, h⟩ else ⟨0, by decide⟩

lemma revOffFast_eq (i : Fin 46) : revOffFast i = revOff i := by
  unfold revOffFast
  have h := revOffFast_ok i
  simp [h, (revOff i).isLt]

/-- Precomputed bitmask of `(u < j)` for `Fin 46`: bits `u+1 .. 45` set! -/
def gtMask (u : Nat) : Nat := FULL46 &&& (FULL46 <<< (u + 1))

lemma testBit_gtMask (u j : Fin 46) : Nat.testBit (gtMask u.val) j.val = decide (u < j) := by
  revert u j; decide +kernel

lemma testBit_compatMaskFast (u j : Fin 46) :
    Nat.testBit (compatMaskFast u) j.val = compatBool u j := by
  rw [compatMaskFast_eq, natTestBit_compatMask]

/-- Ultra-fast integer free-face evaluator:
uses `compatMaskFast`, `revOffFast`, `stateOfNat`, and `dpFaceFast`! -/
def gfIntFast (tp : Fin 46) (ff : Nat) : Nat :=
  Q_UB ^ 9 + (List.finRange 46).foldl (fun acc u =>
    if Nat.testBit ff u.val then acc
    else
      forceNat (compatMaskFast u &&& (FULL46 ^^^ ff) &&& gtMask u.val) fun allowU =>
      let r_u := revOffFast u
      let w0 := stWVal (stateOfNat r_u 0 (notCompatMask r_u ||| blockMaskFast tp u))
      let dp := dpFaceFast (fun j =>
        if Nat.testBit allowU j.val then
          let r_j := revOffFast j
          stWVal (stateOfNat r_j (blockMaskFast u j)
            (notCompatMask r_j ||| blockMaskFast tp j ||| blockMaskFast u j))
        else 0) Q_UB
      forceNat (acc + w0 * dp) id) 0

/-- Ultra-fast integer parent-face evaluator! -/
def gpIntFast (tp : Fin 46) (pf : Nat) : Nat :=
  forceNat (compatMaskFast tp &&& (FULL46 ^^^ pf)) fun allowP =>
  Q_UB ^ 9 + (List.finRange 46).foldl (fun acc u =>
    if !Nat.testBit allowP u.val then acc
    else
      forceNat (compatMaskFast u &&& allowP &&& gtMask u.val) fun allowU =>
      let r_u := revOffFast u
      let w0 := stWVal (stateOfNat r_u (blockMaskFast tp u)
        (notCompatMask r_u ||| blockMaskFast tp u))
      let dp := dpFaceFast (fun j =>
        if Nat.testBit allowU j.val then
          let r_j := revOffFast j
          stWVal (stateOfNat r_j (blockMaskFast tp j ||| blockMaskFast u j)
            (notCompatMask r_j ||| blockMaskFast tp j ||| blockMaskFast u j))
        else 0) Q_UB
      forceNat (acc + w0 * dp) id) 0

lemma testBit_not_ff (ff : Nat) (k : Fin 46) :
    Nat.testBit (FULL46 ^^^ ff) k.val = !Nat.testBit ff k.val := by
  have hfull : Nat.testBit FULL46 k.val = true := by revert k; decide +kernel
  rw [Nat.testBit_xor, hfull]; cases Nat.testBit ff k.val <;> rfl

lemma gfIntFast_eq (tp : Fin 46) (ff : Nat) :
    gfIntFast tp ff = gfInt ubCert4889 tp ff := by
  unfold gfIntFast gfInt
  congr 1
  congr 1
  funext acc u
  simp only [forceNat_eq, id_eq]
  split_ifs with hff
  · rfl
  · congr 1
    have h0 : stWVal (stateOfNat (revOffFast u) 0 (notCompatMask (revOffFast u) ||| blockMaskFast tp u)) =
        ubCert4889.stW (ubCert4889.cf0 tp u) := by
      simp only [ubCert4889, cf0Fn, stateOf, revOffFast_eq]
      rcases Option.isSome_iff_exists.mp (cf0_hits tp u) with ⟨sid, hfind⟩
      have hlt := (StateBST.find_valid (all_bst_valid (revOff u)) hfind).1
      have hnat : stateOfNat (revOff u) 0 (notCompatMask (revOff u) ||| blockMaskFast tp u) = sid := by
        simp [stateOfNat, hfind]
      simp [hnat, hlt]
    rw [h0]
    congr 1
    rw [dpFaceFast_eq]
    congr 1
    funext j
    have hcond : Nat.testBit (compatMaskFast u &&& (FULL46 ^^^ ff) &&& gtMask u.val) j.val =
        (!Nat.testBit ff j.val && compatBool u j && decide (u < j)) := by
      rw [Nat.testBit_and, Nat.testBit_and, testBit_compatMaskFast, testBit_not_ff, testBit_gtMask]
      cases Nat.testBit ff j.val <;> cases compatBool u j <;> cases decide (u < j) <;> rfl
    rw [hcond]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [ubCert4889, cfuFn, stateOf, revOffFast_eq]
      have hhit : ((bstOfTp (revOff j)).find (blockMaskFast u j)
          (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j)).isSome = true := by
        have ha := cfu_hits_all tp; unfold checkCfuTp at ha; rw [List.all_eq_true] at ha
        have hb := ha u (List.mem_finRange u); rw [List.all_eq_true] at hb
        have h3 := hb j (List.mem_finRange j); simp [hc.1.2, hc.2] at h3; exact h3
      rcases Option.isSome_iff_exists.mp hhit with ⟨sid, hfind⟩
      have hlt := (StateBST.find_valid (all_bst_valid (revOff j)) hfind).1
      have hnat : stateOfNat (revOff j) (blockMaskFast u j)
          (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j) = sid := by
        simp [stateOfNat, hfind]
      simp [hnat, hlt]
    · rfl

lemma gpIntFast_eq (tp : Fin 46) (pf : Nat) :
    gpIntFast tp pf = gpInt ubCert4889 tp pf := by
  unfold gpIntFast gpInt
  simp only [forceNat_eq]
  congr 1
  congr 1
  funext acc u
  simp only [id_eq]
  have hu_cond : (!Nat.testBit (compatMaskFast tp &&& (FULL46 ^^^ pf)) u.val) =
      (!compatBool tp u || Nat.testBit pf u.val) := by
    rw [Nat.testBit_and, testBit_compatMaskFast, testBit_not_ff]
    cases compatBool tp u <;> cases Nat.testBit pf u.val <;> rfl
  rw [hu_cond]
  split_ifs with hskip
  · rfl
  · have hctpu : compatBool tp u = true := by
      cases h1 : compatBool tp u <;> cases h2 : Nat.testBit pf u.val <;> simp_all
    congr 1
    have h0 : stWVal (stateOfNat (revOffFast u) (blockMaskFast tp u)
        (notCompatMask (revOffFast u) ||| blockMaskFast tp u)) =
        ubCert4889.stW (ubCert4889.cp0 tp u) := by
      simp only [ubCert4889, cp0Fn, stateOf, revOffFast_eq]
      have hh := cp0_hits tp u; simp [hctpu] at hh
      rcases Option.isSome_iff_exists.mp hh with ⟨sid, hfind⟩
      have hlt := (StateBST.find_valid (all_bst_valid (revOff u)) hfind).1
      have hnat : stateOfNat (revOff u) (blockMaskFast tp u)
          (notCompatMask (revOff u) ||| blockMaskFast tp u) = sid := by
        simp [stateOfNat, hfind]
      simp [hnat, hlt]
    rw [h0]
    congr 1
    rw [dpFaceFast_eq]
    congr 1
    funext j
    have hcond : Nat.testBit (compatMaskFast u &&& (compatMaskFast tp &&& (FULL46 ^^^ pf)) &&& gtMask u.val) j.val =
        (compatBool tp j && !Nat.testBit pf j.val && compatBool u j && decide (u < j)) := by
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
          testBit_compatMaskFast, testBit_compatMaskFast, testBit_not_ff, testBit_gtMask]
      cases compatBool tp j <;> cases Nat.testBit pf j.val <;> cases compatBool u j <;> cases decide (u < j) <;> rfl
    rw [hcond]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [ubCert4889, cpuFn, stateOf, revOffFast_eq]
      have hhit : ((bstOfTp (revOff j)).find (blockMaskFast tp j ||| blockMaskFast u j)
          (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j)).isSome = true := by
        have ha := cpu_hits_all tp; unfold checkCpuTp at ha; rw [List.all_eq_true] at ha
        have hb := ha u (List.mem_finRange u); rw [List.all_eq_true] at hb
        have h3 := hb j (List.mem_finRange j); simp [hctpu, hc.1.1.1, hc.1.2, hc.2] at h3; exact h3
      rcases Option.isSome_iff_exists.mp hhit with ⟨sid, hfind⟩
      have hlt := (StateBST.find_valid (all_bst_valid (revOff j)) hfind).1
      have hnat : stateOfNat (revOff j) (blockMaskFast tp j ||| blockMaskFast u j)
          (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j) = sid := by
        simp [stateOfNat, hfind]
      simp [hnat, hlt]
    · rfl

def checkGFRangeFast (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let id := lo + d
    if h : id < N_FF then
      let tp : Fin 46 := ⟨ffTpNat id, ffTpNat_lt ⟨id, h⟩⟩
      decide (gfIntFast tp (ffMaskVal id) ≤ gfBoundVal id)
    else true

def checkGPRangeFast (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let id := lo + d
    if h : id < N_PF then
      let tp : Fin 46 := ⟨pfTpNat id, pfTpNat_lt ⟨id, h⟩⟩
      decide (gpIntFast tp (pfMaskVal id) ≤ gpBoundVal id)
    else true

lemma gf_of_checkRangeFast {lo hi : Nat} (hc : checkGFRangeFast lo hi = true)
    {id : Fin N_FF} (hlo : lo ≤ id.val) (hhi : id.val < hi) :
    gfInt ubCert4889 ⟨ffTpNat id.val, ffTpNat_lt id⟩ (ffMaskVal id.val) ≤ gfBoundVal id.val := by
  rw [← gfIntFast_eq]
  unfold checkGFRangeFast at hc
  rw [List.all_eq_true] at hc
  have hd : id.val - lo < hi - lo := by omega
  have h1 := hc (id.val - lo) (List.mem_range.mpr hd)
  have heq : lo + (id.val - lo) = id.val := by omega
  simp only [heq, id.isLt, ↓reduceDIte, decide_eq_true_eq] at h1
  exact h1

lemma gp_of_checkRangeFast {lo hi : Nat} (hc : checkGPRangeFast lo hi = true)
    {id : Fin N_PF} (hlo : lo ≤ id.val) (hhi : id.val < hi) :
    gpInt ubCert4889 ⟨pfTpNat id.val, pfTpNat_lt id⟩ (pfMaskVal id.val) ≤ gpBoundVal id.val := by
  rw [← gpIntFast_eq]
  unfold checkGPRangeFast at hc
  rw [List.all_eq_true] at hc
  have hd : id.val - lo < hi - lo := by omega
  have h1 := hc (id.val - lo) (List.mem_range.mpr hd)
  have heq : lo + (id.val - lo) = id.val := by omega
  simp only [heq, id.isLt, ↓reduceDIte, decide_eq_true_eq] at h1
  exact h1

end LegoMu.UBCert
