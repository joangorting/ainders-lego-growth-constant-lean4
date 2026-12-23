module

public import LegoMu.UBCertData

@[expose] public section

/-!
# L2.5 Certificate Structural Verification & `UBL25Cert 4889` Construction
-/

namespace LegoMu.UBCert

lemma compatMaskFast_eq : ∀ i : Fin 46, compatMaskFast i = compatMask i := by decide +kernel

lemma blockMaskFast_eq : ∀ q j : Fin 46, blockMaskFast q j = blockMask q j := by decide +kernel

lemma natTestBit_compatMask (i k : Fin 46) :
    Nat.testBit (compatMask i) k.val = compatBool i k := by
  have h := testBit_compatMask i k
  simpa [LegoMu.testBit, Nat.testBit] using h

lemma natTestBit_blockMask (q j k : Fin 46) :
    Nat.testBit (blockMask q j) k.val = blockBool q j k := by
  have h := LegoMu.testBit_blockMask q j k
  simpa [LegoMu.testBit, Nat.testBit] using h

lemma testBit_notCompatMask (i k : Fin 46) :
    Nat.testBit (notCompatMask i) k.val = !compatBool i k := by
  have hfull : Nat.testBit FULL46 k.val = true := by
    revert k; decide +kernel
  unfold notCompatMask
  rw [compatMaskFast_eq i, Nat.testBit_and, hfull, Bool.true_and, Nat.testBit_xor, hfull,
      natTestBit_compatMask]
  cases compatBool i k <;> rfl

/-- Check a predicate on every leaf of a `BTree` (O(depth) recursion — zero deep Fin recursion!). -/
def BTree.allLeaves {α : Type} (p : α → Bool) : BTree α → Bool
  | .L v => p v
  | .N l r => l.allLeaves p && r.allLeaves p

lemma BTree.allLeaves_get {α : Type} {p : α → Bool} {t : BTree α}
    (h : t.allLeaves p = true) (d i : Nat) : p (t.get d i) = true := by
  induction t generalizing d i with
  | L v => simpa [BTree.allLeaves, BTree.get] using h
  | N l r ihl ihr =>
    simp only [BTree.allLeaves, Bool.and_eq_true] at h
    cases d with
    | zero => exact ihl h.1 0 0
    | succ d' =>
      unfold BTree.get
      split_ifs
      · exact ihr h.2 d' i
      · exact ihl h.1 d' i

lemma stPacked_ok : stPackedTree.allLeaves (fun v => decide ((v &&& 63) < 46) && decide (0 < (v >>> 28))) = true := by
  decide +kernel

lemma stTpNat_lt (i : Fin M_UB) : stTpNat i.val < 46 := by
  have h := BTree.allLeaves_get stPacked_ok 13 i.val
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

lemma stWVal_pos (i : Fin M_UB) : 0 < stWVal i.val := by
  have h := BTree.allLeaves_get stPacked_ok 13 i.val
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

def stTpFin (i : Fin M_UB) : Fin 46 := ⟨stTpNat i.val, stTpNat_lt i⟩

def StateBST.allValid (tp : Fin 46) : StateBST → Bool
  | .E => true
  | .B f0 p0 sid l r =>
    decide (sid < M_UB) && (stTpNat sid == tp.val) &&
      (stFFVal sid == f0) && (stPFVal sid == p0) &&
      l.allValid tp && r.allValid tp

lemma StateBST.find_valid {tp : Fin 46} {t : StateBST} (hv : t.allValid tp = true)
    {ff pf sid : Nat} (hfind : t.find ff pf = some sid) :
    sid < M_UB ∧ stTpNat sid = tp.val ∧ stFFVal sid = ff ∧ stPFVal sid = pf := by
  induction t with
  | E => simp [StateBST.find] at hfind
  | B f0 p0 s0 l r ihl ihr =>
    simp only [StateBST.allValid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    rcases hv with ⟨⟨⟨⟨⟨hs0, htp0⟩, hff0⟩, hpf0⟩, hl⟩, hr⟩
    unfold StateBST.find at hfind
    split_ifs at hfind with heq hlt
    · simp only [Option.some.injEq] at hfind
      subst hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      exact ⟨hs0, htp0, heq.1 ▸ hff0, heq.2 ▸ hpf0⟩
    · exact ihl hl hfind
    · exact ihr hr hfind

lemma all_bst_valid : ∀ tp : Fin 46, (bstOfTp tp).allValid tp = true := by decide +kernel

lemma stateOf_spec {tp : Fin 46} {ff pf : Nat} (hhit : ((bstOfTp tp).find ff pf).isSome = true) :
    stTpFin (stateOf tp ff pf) = tp ∧
    stFFVal (stateOf tp ff pf).val = ff ∧
    stPFVal (stateOf tp ff pf).val = pf := by
  rcases Option.isSome_iff_exists.mp hhit with ⟨sid, hfind⟩
  obtain ⟨hlt, htp, hff, hpf⟩ := StateBST.find_valid (all_bst_valid tp) hfind
  have hnat : stateOfNat tp ff pf = sid := by simp [stateOfNat, hfind]
  have hval : (stateOf tp ff pf).val = sid := by simp [stateOf, hnat, hlt]
  refine ⟨Fin.ext (by simp [stTpFin, hval, htp]), by rw [hval]; exact hff, by rw [hval]; exact hpf⟩

lemma root_hits : ∀ u : Fin 46,
    ((bstOfTp (revOff u)).find 0 (notCompatMask (revOff u))).isSome = true := by decide +kernel

lemma cf0_hits : ∀ tp u : Fin 46,
    ((bstOfTp (revOff u)).find 0 (notCompatMask (revOff u) ||| blockMaskFast tp u)).isSome = true := by
  decide +kernel

lemma cp0_hits : ∀ tp u : Fin 46,
    (!compatBool tp u ||
      ((bstOfTp (revOff u)).find (blockMaskFast tp u)
        (notCompatMask (revOff u) ||| blockMaskFast tp u)).isSome) = true := by
  decide +kernel

def checkCfuTp (tp : Fin 46) : Bool :=
  (List.finRange 46).all fun u =>
    (List.finRange 46).all fun j =>
      !(compatBool u j && decide (u < j)) ||
        ((bstOfTp (revOff j)).find (blockMaskFast u j)
          (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j)).isSome

def checkCpuTp (tp : Fin 46) : Bool :=
  (List.finRange 46).all fun u =>
    (List.finRange 46).all fun j =>
      !(compatBool tp u && compatBool tp j && compatBool u j && decide (u < j)) ||
        ((bstOfTp (revOff j)).find (blockMaskFast tp j ||| blockMaskFast u j)
          (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j)).isSome

lemma cfu_hits_all : ∀ tp : Fin 46, checkCfuTp tp = true := by decide +kernel
lemma cpu_hits_all : ∀ tp : Fin 46, checkCpuTp tp = true := by decide +kernel

lemma cfu_hit (tp u j : Fin 46) (hc : compatBool u j = true) (hlt : u < j) :
    ((bstOfTp (revOff j)).find (blockMaskFast u j)
      (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j)).isSome = true := by
  have h1 := cfu_hits_all tp
  unfold checkCfuTp at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 u (List.mem_finRange u)
  rw [List.all_eq_true] at h2
  have h3 := h2 j (List.mem_finRange j)
  simp [hc, hlt] at h3
  exact h3

lemma cpu_hit (tp u j : Fin 46)
    (h1 : compatBool tp u = true) (h2 : compatBool tp j = true)
    (h3 : compatBool u j = true) (hlt : u < j) :
    ((bstOfTp (revOff j)).find (blockMaskFast tp j ||| blockMaskFast u j)
      (notCompatMask (revOff j) ||| blockMaskFast tp j ||| blockMaskFast u j)).isSome = true := by
  have ha := cpu_hits_all tp
  unfold checkCpuTp at ha
  rw [List.all_eq_true] at ha
  have hb := ha u (List.mem_finRange u)
  rw [List.all_eq_true] at hb
  have hc := hb j (List.mem_finRange j)
  simp [h1, h2, h3, hlt] at hc
  exact hc

def ubCert4889 : UBL25Cert M_UB where
  Q := Q_UB
  hQ := by decide
  lamNum := 418
  lamDen := 3
  hLamNum := by decide
  hLamDen := by decide
  stTp := stTpFin
  stFF := fun i => stFFVal i.val
  stPF := fun i => stPFVal i.val
  stW := fun i => stWVal i.val
  hW_pos := stWVal_pos
  rootSt := rootStFn
  cf0 := cf0Fn
  cfu := cfuFn
  cp0 := cp0Fn
  cpu := cpuFn
  hroot_tp := fun u => (stateOf_spec (root_hits u)).1
  hroot_ff := fun u k => by unfold rootStFn; rw [(stateOf_spec (root_hits u)).2.1]; simp
  hroot_pf := fun u k hb => by
    unfold rootStFn at hb; rw [(stateOf_spec (root_hits u)).2.2, testBit_notCompatMask] at hb
    simpa using hb
  hcf0_tp := fun tp u => (stateOf_spec (cf0_hits tp u)).1
  hcf0_ff := fun tp u k => by unfold cf0Fn; rw [(stateOf_spec (cf0_hits tp u)).2.1]; simp
  hcf0_pf := fun tp u k hb => by
    unfold cf0Fn at hb; rw [(stateOf_spec (cf0_hits tp u)).2.2, Nat.testBit_or, testBit_notCompatMask,
        blockMaskFast_eq, natTestBit_blockMask, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · left; simpa using h1
    · right; exact h2
  hcfu_tp := fun tp u j hc hlt => (stateOf_spec (cfu_hit tp u j hc hlt)).1
  hcfu_ff := fun tp u j k hc hlt hb => by
    unfold cfuFn at hb; rw [(stateOf_spec (cfu_hit tp u j hc hlt)).2.1, blockMaskFast_eq, natTestBit_blockMask] at hb
    exact hb
  hcfu_pf := fun tp u j k hc hlt hb => by
    unfold cfuFn at hb; rw [(stateOf_spec (cfu_hit tp u j hc hlt)).2.2, Nat.testBit_or, Nat.testBit_or,
        testBit_notCompatMask, blockMaskFast_eq, blockMaskFast_eq,
        natTestBit_blockMask, natTestBit_blockMask, Bool.or_eq_true, Bool.or_eq_true] at hb
    rcases hb with (h1 | h2) | h3
    · left; simpa using h1
    · right; left; exact h2
    · right; right; exact h3
  hcp0_tp := fun tp u hc => by
    have hh := cp0_hits tp u; simp [hc] at hh
    exact (stateOf_spec hh).1
  hcp0_ff := fun tp u k hc hb => by
    have hh := cp0_hits tp u; simp [hc] at hh
    unfold cp0Fn at hb; rw [(stateOf_spec hh).2.1, blockMaskFast_eq, natTestBit_blockMask] at hb
    exact hb
  hcp0_pf := fun tp u k hc hb => by
    have hh := cp0_hits tp u; simp [hc] at hh
    unfold cp0Fn at hb; rw [(stateOf_spec hh).2.2, Nat.testBit_or, testBit_notCompatMask,
        blockMaskFast_eq, natTestBit_blockMask, Bool.or_eq_true] at hb
    rcases hb with h1 | h2
    · left; simpa using h1
    · right; exact h2
  hcpu_tp := fun tp u j h1 h2 h3 hlt => (stateOf_spec (cpu_hit tp u j h1 h2 h3 hlt)).1
  hcpu_ff := fun tp u j k h1 h2 h3 hlt hb => by
    unfold cpuFn at hb; rw [(stateOf_spec (cpu_hit tp u j h1 h2 h3 hlt)).2.1, Nat.testBit_or,
        blockMaskFast_eq, blockMaskFast_eq, natTestBit_blockMask, natTestBit_blockMask, Bool.or_eq_true] at hb
    exact hb
  hcpu_pf := fun tp u j k h1 h2 h3 hlt hb => by
    unfold cpuFn at hb; rw [(stateOf_spec (cpu_hit tp u j h1 h2 h3 hlt)).2.2, Nat.testBit_or, Nat.testBit_or,
        testBit_notCompatMask, blockMaskFast_eq, blockMaskFast_eq,
        natTestBit_blockMask, natTestBit_blockMask, Bool.or_eq_true, Bool.or_eq_true] at hb
    rcases hb with (ha | hb') | hc'
    · left; simpa using ha
    · right; left; exact hb'
    · right; right; exact hc'

def checkAllStateProds : Bool :=
  (List.finRange M_UB).all fun s =>
    let fi := stFFId s.val
    let pi := stPFId s.val
    decide (fi < N_FF) && decide (pi < N_PF) &&
      (ffTpNat fi == stTpNat s.val) && (pfTpNat pi == stTpNat s.val) &&
      decide (gfBoundVal fi * gpBoundVal pi * 3 ≤ 418 * stWVal s.val * Q_UB ^ 17)

lemma all_state_prods_ok : checkAllStateProds = true := by decide +kernel

lemma ffPacked_ok : ffPackedTree.allLeaves (fun v => decide ((v &&& 63) < 46)) = true := by decide +kernel
lemma pfPacked_ok : pfPackedTree.allLeaves (fun v => decide ((v &&& 63) < 46)) = true := by decide +kernel

lemma ffTpNat_lt (id : Fin N_FF) : ffTpNat id.val < 46 := by
  have h := BTree.allLeaves_get ffPacked_ok 11 id.val
  simpa [ffTpNat] using h

lemma pfTpNat_lt (id : Fin N_PF) : pfTpNat id.val < 46 := by
  have h := BTree.allLeaves_get pfPacked_ok 11 id.val
  simpa [pfTpNat] using h

def checkGFRange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let id := lo + d
    if h : id < N_FF then
      let tp : Fin 46 := ⟨ffTpNat id, ffTpNat_lt ⟨id, h⟩⟩
      decide (gfInt ubCert4889 tp (ffMaskVal id) ≤ gfBoundVal id)
    else true

def checkGPRange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun d =>
    let id := lo + d
    if h : id < N_PF then
      let tp : Fin 46 := ⟨pfTpNat id, pfTpNat_lt ⟨id, h⟩⟩
      decide (gpInt ubCert4889 tp (pfMaskVal id) ≤ gpBoundVal id)
    else true

lemma gf_of_checkRange {lo hi : Nat} (hc : checkGFRange lo hi = true)
    {id : Fin N_FF} (hlo : lo ≤ id.val) (hhi : id.val < hi) :
    gfInt ubCert4889 ⟨ffTpNat id.val, ffTpNat_lt id⟩ (ffMaskVal id.val) ≤ gfBoundVal id.val := by
  unfold checkGFRange at hc
  rw [List.all_eq_true] at hc
  have hd : id.val - lo < hi - lo := by omega
  have h1 := hc (id.val - lo) (List.mem_range.mpr hd)
  have heq : lo + (id.val - lo) = id.val := by omega
  simp only [heq, id.isLt, ↓reduceDIte, decide_eq_true_eq] at h1
  exact h1

lemma gp_of_checkRange {lo hi : Nat} (hc : checkGPRange lo hi = true)
    {id : Fin N_PF} (hlo : lo ≤ id.val) (hhi : id.val < hi) :
    gpInt ubCert4889 ⟨pfTpNat id.val, pfTpNat_lt id⟩ (pfMaskVal id.val) ≤ gpBoundVal id.val := by
  unfold checkGPRange at hc
  rw [List.all_eq_true] at hc
  have hd : id.val - lo < hi - lo := by omega
  have h1 := hc (id.val - lo) (List.mem_range.mpr hd)
  have heq : lo + (id.val - lo) = id.val := by omega
  simp only [heq, id.isLt, ↓reduceDIte, decide_eq_true_eq] at h1
  exact h1

end LegoMu.UBCert
