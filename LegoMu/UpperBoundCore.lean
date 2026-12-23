module

public import LegoMu.Defs
public import LegoMu.Symmetry
public import LegoMu.Fekete
public import LegoMu.Limits
public import LegoMu.LocalFrame
public import LegoMu.HellyDP

@[expose] public section

/-!
# Upper Bound Core: FIFO BFS Cluster-Partition Induction (L2.5 First-Sibling-Fixed)

Proves that any valid `UBL25Cert M` satisfying the 4-column Helly DP product inequality
  `gfInt c (c.stTp s) (c.stFF s) * gpInt c (c.stTp s) (c.stPF s) * c.lamDen ≤ c.lamNum * c.stW s * c.Q ^ 17`
for every state `s : Fin M` implies the exponential rooted-building bound
  `∀ n ≥ 1, (rootedCount n : ℝ) ≤ C_root * (lamNum / lamDen) ^ n`,
and hence both Fekete convergence (`tendsto_legoMu_of_exp_ub`) and `legoMu ≤ (lamNum : ℝ) / lamDen`.
-/

namespace LegoMu

open scoped BigOperators

/-- Certificate structure for the L2.5 first-sibling-fixed cluster-partition upper bound. -/
structure UBL25Cert (M : Nat) where
  Q : Nat
  hQ : 0 < Q
  lamNum : Nat
  lamDen : Nat
  hLamNum : 0 < lamNum
  hLamDen : 0 < lamDen
  stTp : Fin M → Fin 46
  stFF : Fin M → Nat
  stPF : Fin M → Nat
  stW : Fin M → Nat
  hW_pos : ∀ s : Fin M, 0 < stW s
  rootSt : Fin 46 → Fin M
  cf0 : Fin 46 → Fin 46 → Fin M
  cfu : Fin 46 → Fin 46 → Fin 46 → Fin M
  cp0 : Fin 46 → Fin 46 → Fin M
  cpu : Fin 46 → Fin 46 → Fin 46 → Fin M
  hroot_tp : ∀ u, stTp (rootSt u) = revOff u
  hroot_ff : ∀ u k : Fin 46, Nat.testBit (stFF (rootSt u)) k.val = false
  hroot_pf : ∀ u k : Fin 46, Nat.testBit (stPF (rootSt u)) k.val = true → compatBool (revOff u) k = false
  hcf0_tp : ∀ tp u, stTp (cf0 tp u) = revOff u
  hcf0_ff : ∀ tp u k : Fin 46, Nat.testBit (stFF (cf0 tp u)) k.val = false
  hcf0_pf : ∀ tp u k : Fin 46, Nat.testBit (stPF (cf0 tp u)) k.val = true →
    compatBool (revOff u) k = false ∨ blockBool tp u k = true
  hcfu_tp : ∀ tp u j, compatBool u j = true → u < j → stTp (cfu tp u j) = revOff j
  hcfu_ff : ∀ tp u j k : Fin 46, compatBool u j = true → u < j →
    Nat.testBit (stFF (cfu tp u j)) k.val = true → blockBool u j k = true
  hcfu_pf : ∀ tp u j k : Fin 46, compatBool u j = true → u < j →
    Nat.testBit (stPF (cfu tp u j)) k.val = true →
    compatBool (revOff j) k = false ∨ blockBool tp j k = true ∨ blockBool u j k = true
  hcp0_tp : ∀ tp u, compatBool tp u = true → stTp (cp0 tp u) = revOff u
  hcp0_ff : ∀ tp u k : Fin 46, compatBool tp u = true →
    Nat.testBit (stFF (cp0 tp u)) k.val = true → blockBool tp u k = true
  hcp0_pf : ∀ tp u k : Fin 46, compatBool tp u = true →
    Nat.testBit (stPF (cp0 tp u)) k.val = true →
    compatBool (revOff u) k = false ∨ blockBool tp u k = true
  hcpu_tp : ∀ tp u j, compatBool tp u = true → compatBool tp j = true → compatBool u j = true → u < j →
    stTp (cpu tp u j) = revOff j
  hcpu_ff : ∀ tp u j k : Fin 46, compatBool tp u = true → compatBool tp j = true → compatBool u j = true → u < j →
    Nat.testBit (stFF (cpu tp u j)) k.val = true → blockBool tp j k = true ∨ blockBool u j k = true
  hcpu_pf : ∀ tp u j k : Fin 46, compatBool tp u = true → compatBool tp j = true → compatBool u j = true → u < j →
    Nat.testBit (stPF (cpu tp u j)) k.val = true →
    compatBool (revOff j) k = false ∨ blockBool tp j k = true ∨ blockBool u j k = true

/-- Exact integer free-face sum `Q^9 * gf(tp, ff)` using `dpFaceInt`. -/
def gfInt {M : Nat} (c : UBL25Cert M) (tp : Fin 46) (ff : Nat) : Nat :=
  c.Q ^ 9 + (List.finRange 46).foldl (fun acc u =>
    if Nat.testBit ff u.val then acc
    else acc + c.stW (c.cf0 tp u) * dpFaceInt (fun j =>
      if !Nat.testBit ff j.val && compatBool u j && decide (u < j) then c.stW (c.cfu tp u j) else 0) c.Q) 0

/-- Exact integer parent-face sum `Q^9 * gp(tp, pf)` using `dpFaceInt`. -/
def gpInt {M : Nat} (c : UBL25Cert M) (tp : Fin 46) (pf : Nat) : Nat :=
  c.Q ^ 9 + (List.finRange 46).foldl (fun acc u =>
    if !compatBool tp u || Nat.testBit pf u.val then acc
    else acc + c.stW (c.cp0 tp u) * dpFaceInt (fun j =>
      if compatBool tp j && !Nat.testBit pf j.val && compatBool u j && decide (u < j) then c.stW (c.cpu tp u j) else 0) c.Q) 0

/-- Real-valued state weight `x(s) = stW s / Q`. -/
noncomputable def certX {M : Nat} (c : UBL25Cert M) (s : Fin M) : ℝ :=
  (c.stW s : ℝ) / (c.Q : ℝ)

/-- Real-valued growth upper bound `lam = lamNum / lamDen`. -/
noncomputable def certLam {M : Nat} (c : UBL25Cert M) : ℝ :=
  (c.lamNum : ℝ) / (c.lamDen : ℝ)

lemma certX_pos {M : Nat} (c : UBL25Cert M) (s : Fin M) : 0 < certX c s := by
  unfold certX
  exact div_pos (by exact_mod_cast c.hW_pos s) (by exact_mod_cast c.hQ)

lemma certLam_pos {M : Nat} (c : UBL25Cert M) : 0 < certLam c := by
  unfold certLam
  exact div_pos (by exact_mod_cast c.hLamNum) (by exact_mod_cast c.hLamDen)

private lemma foldl_finRange_eq_sum (f : Fin 46 → Nat) :
    ((List.finRange 46).foldl (fun acc u => acc + f u) 0 : Nat) = ∑ u : Fin 46, f u := by
  have hshift : ∀ (l : List (Fin 46)) (a : Nat),
      l.foldl (fun acc u => acc + f u) a = a + l.foldl (fun acc u => acc + f u) 0 := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + f x), ih (f x)]; omega
  have hnodup : ∀ (l : List (Fin 46)), l.Nodup →
      l.foldl (fun acc u => acc + f u) 0 = ∑ u ∈ l.toFinset, f u := by
    intro l hnd; induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.foldl_cons, Nat.zero_add, List.toFinset_cons]
      rw [hshift xs (f x), ih hnd', Finset.sum_insert (by simpa using hx)]
  rw [hnodup (List.finRange 46) (List.nodup_finRange 46)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext u; simp

lemma gfInt_div_eq {M : Nat} (c : UBL25Cert M) (tp : Fin 46) (ff : Nat) :
    (gfInt c tp ff : ℝ) / (c.Q : ℝ) ^ 9 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 46))).filter
          (fun S => IsIndepFace S ∧ ∀ k ∈ S, (!Nat.testBit ff k.val) = true),
        if hne : S.Nonempty then
          certX c (c.cf0 tp (S.min' hne)) *
            ∏ k ∈ S.erase (S.min' hne), certX c (c.cfu tp (S.min' hne) k)
        else 1 := by
  have hQr : (c.Q : ℝ) ≠ 0 := by exact_mod_cast c.hQ.ne'
  rw [← firstSibling_indep_sum (allow := fun k => !Nat.testBit ff k.val)
        (w0 := fun u => certX c (c.cf0 tp u))
        (w1 := fun u k => certX c (c.cfu tp u k))]
  unfold gfInt
  have hfold : (List.finRange 46).foldl (fun acc u =>
      if Nat.testBit ff u.val then acc
      else acc + c.stW (c.cf0 tp u) * dpFaceInt (fun j =>
        if !Nat.testBit ff j.val && compatBool u j && decide (u < j) then c.stW (c.cfu tp u j) else 0) c.Q) 0 =
      ∑ u : Fin 46, (if !Nat.testBit ff u.val then
        c.stW (c.cf0 tp u) * dpFaceInt (fun j =>
          if !Nat.testBit ff j.val && compatBool u j && decide (u < j) then c.stW (c.cfu tp u j) else 0) c.Q
        else 0) := by
    rw [← foldl_finRange_eq_sum]
    congr 1; funext acc u
    cases Nat.testBit ff u.val <;> simp
  rw [hfold, Nat.cast_add, add_div, Nat.cast_pow, div_self (pow_ne_zero 9 hQr)]
  apply congrArg (1 + ·)
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [← div_eq_mul_inv]
  cases hbu : !Nat.testBit ff u.val
  · simp
  · simp only [↓reduceIte, Nat.cast_mul]
    rw [show (c.Q : ℝ) ^ 9 = (c.Q : ℝ) * (c.Q : ℝ) ^ 8 by ring, mul_div_mul_comm]
    unfold certX
    apply congrArg (((c.stW _ : ℝ) / (c.Q : ℝ)) * ·)
    rw [dpFaceInt_eq_indep_sum _ c.hQ]
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.prod_congr rfl
    intro k _
    split_ifs <;> simp

lemma gpInt_div_eq {M : Nat} (c : UBL25Cert M) (tp : Fin 46) (pf : Nat) :
    (gpInt c tp pf : ℝ) / (c.Q : ℝ) ^ 9 =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 46))).filter
          (fun S => IsIndepFace S ∧ ∀ k ∈ S, (compatBool tp k && !Nat.testBit pf k.val) = true),
        if hne : S.Nonempty then
          certX c (c.cp0 tp (S.min' hne)) *
            ∏ k ∈ S.erase (S.min' hne), certX c (c.cpu tp (S.min' hne) k)
        else 1 := by
  have hQr : (c.Q : ℝ) ≠ 0 := by exact_mod_cast c.hQ.ne'
  rw [← firstSibling_indep_sum (allow := fun k => compatBool tp k && !Nat.testBit pf k.val)
        (w0 := fun u => certX c (c.cp0 tp u))
        (w1 := fun u k => certX c (c.cpu tp u k))]
  unfold gpInt
  have hfold : (List.finRange 46).foldl (fun acc u =>
      if !compatBool tp u || Nat.testBit pf u.val then acc
      else acc + c.stW (c.cp0 tp u) * dpFaceInt (fun j =>
        if compatBool tp j && !Nat.testBit pf j.val && compatBool u j && decide (u < j) then c.stW (c.cpu tp u j) else 0) c.Q) 0 =
      ∑ u : Fin 46, (if compatBool tp u && !Nat.testBit pf u.val then
        c.stW (c.cp0 tp u) * dpFaceInt (fun j =>
          if compatBool tp j && !Nat.testBit pf j.val && compatBool u j && decide (u < j) then c.stW (c.cpu tp u j) else 0) c.Q
        else 0) := by
    rw [← foldl_finRange_eq_sum]
    congr 1; funext acc u
    cases compatBool tp u <;> cases Nat.testBit pf u.val <;> simp
  rw [hfold, Nat.cast_add, add_div, Nat.cast_pow, div_self (pow_ne_zero 9 hQr)]
  apply congrArg (1 + ·)
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [← div_eq_mul_inv]
  cases hbu : (compatBool tp u && !Nat.testBit pf u.val)
  · simp
  · simp only [↓reduceIte, Nat.cast_mul]
    rw [show (c.Q : ℝ) ^ 9 = (c.Q : ℝ) * (c.Q : ℝ) ^ 8 by ring, mul_div_mul_comm]
    unfold certX
    apply congrArg (((c.stW _ : ℝ) / (c.Q : ℝ)) * ·)
    rw [dpFaceInt_eq_indep_sum _ c.hQ]
    apply Finset.sum_congr rfl
    intro T _
    apply Finset.prod_congr rfl
    intro k _
    split_ifs <;> simp

lemma cert_prod_le {M : Nat} (c : UBL25Cert M) (s : Fin M)
    (hineq : gfInt c (c.stTp s) (c.stFF s) * gpInt c (c.stTp s) (c.stPF s) * c.lamDen ≤
      c.lamNum * c.stW s * c.Q ^ 17) :
    ((gfInt c (c.stTp s) (c.stFF s) : ℝ) / (c.Q : ℝ) ^ 9) *
      ((gpInt c (c.stTp s) (c.stPF s) : ℝ) / (c.Q : ℝ) ^ 9) ≤
      certLam c * certX c s := by
  have hQr : (0 : ℝ) < (c.Q : ℝ) := by exact_mod_cast c.hQ
  have hDr : (0 : ℝ) < (c.lamDen : ℝ) := by exact_mod_cast c.hLamDen
  have hineqR : ((gfInt c (c.stTp s) (c.stFF s) : ℝ) * (gpInt c (c.stTp s) (c.stPF s) : ℝ)) * (c.lamDen : ℝ) ≤
      ((c.lamNum : ℝ) * (c.stW s : ℝ)) * (c.Q : ℝ) ^ 17 := by exact_mod_cast hineq
  unfold certLam certX
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, div_le_div_iff₀ (pow_pos hQr 18) (mul_pos hDr hQr)]
  have h18 : (c.Q : ℝ) ^ (9 + 9) = (c.Q : ℝ) ^ 17 * (c.Q : ℝ) := by ring
  rw [h18]
  nlinarith

/-- A FIFO queue item representing an unpopped visited brick `b` with frame `d`,
parent face direction `upPar`, and L2.5 state index `st`. -/
structure QItem (M : Nat) where
  b : Brick
  d : Fin 4
  upPar : Bool
  st : Fin M
deriving DecidableEq

/-- Bricks that are guaranteed to be popped before item `idx` in `Q`:
either already in `Popped`, or `e'.b` for some earlier queue item `idx' < idx`. -/
def BeforeInQ {M : Nat} (Popped : Finset Brick) (Q : List (QItem M)) (idx : Nat) (w : Brick) : Prop :=
  w ∈ Popped ∨ ∃ (j : Nat) (hj : j < Q.length), j < idx ∧ (Q[j]'hj).b = w

/-- A brick `x` is reachable from `Seeds` inside `Pool` via the LEGO adjacency relation. -/
def ReachableIn (Pool Seeds : Finset Brick) (x : Brick) : Prop :=
  ∃ s ∈ Seeds, Relation.ReflTransGen (fun u v => u ∈ Pool ∧ v ∈ Pool ∧ Brick.adjacent u v) s x

/-- The exact FIFO BFS invariant for a partial exploration `(Popped, V, Q)` with remaining
unvisited bricks `R`. -/
structure ValidBFSState {M : Nat} (c : UBL25Cert M)
    (Popped V : Finset Brick) (Q : List (QItem M)) (R : Finset Brick) : Prop where
  disjVR : Disjoint V R
  pairDisj : ∀ a ∈ V ∪ R, ∀ b ∈ V ∪ R, a ≠ b → Brick.disjoint3D a b
  poppedSubV : Popped ⊆ V
  noAdjPopped : ∀ p ∈ Popped, ∀ r ∈ R, ¬Brick.adjacent p r
  qBricksInV : ∀ e ∈ Q, e.b ∈ V
  qDir : ∀ e ∈ Q, DirMatches e.b e.d
  qParPopped : ∀ e ∈ Q, placeRel e.b e.d e.upPar (c.stTp e.st) ∈ Popped
  qFF_forbid : ∀ (idx : Nat) (hidx : idx < Q.length) (k : Fin 46),
    Nat.testBit (c.stFF (Q[idx]'hidx).st) k.val = true →
    ∃ w, BeforeInQ Popped Q idx w ∧ Brick.adjacent (placeRel (Q[idx]'hidx).b (Q[idx]'hidx).d (!(Q[idx]'hidx).upPar) k) w
  qPF_forbid : ∀ (idx : Nat) (hidx : idx < Q.length) (k : Fin 46),
    Nat.testBit (c.stPF (Q[idx]'hidx).st) k.val = true →
    compatBool (c.stTp (Q[idx]'hidx).st) k = false ∨
      ∃ w, BeforeInQ Popped Q idx w ∧ Brick.adjacent (placeRel (Q[idx]'hidx).b (Q[idx]'hidx).d (Q[idx]'hidx).upPar k) w
  reach : ∀ r ∈ R, ReachableIn (R ∪ (Q.map QItem.b).toFinset) (Q.map QItem.b).toFinset r

lemma validBFS_nil_empty {M : Nat} {c : UBL25Cert M} {Popped V R : Finset Brick}
    (h : ValidBFSState c Popped V [] R) : R = ∅ := by
  by_contra hne
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨s, hs, _⟩ := h.reach r hr
  simp at hs

lemma not_mem_R_of_adj_popped {M : Nat} {c : UBL25Cert M} {Popped V R : Finset Brick}
    {Q : List (QItem M)} (h : ValidBFSState c Popped V Q R)
    {w x : Brick} (hw : w ∈ Popped) (hadj : Brick.adjacent x w) : x ∉ R := by
  intro hx
  exact h.noAdjPopped w hw x hx (Brick.adjacent_symm hadj)

lemma not_mem_R_of_incompat_par {M : Nat} {c : UBL25Cert M} {Popped V R : Finset Brick}
    {Q : List (QItem M)} (h : ValidBFSState c Popped V Q R)
    {b : Brick} {d : Fin 4} {up : Bool} {tp k : Fin 46}
    (hpar : placeRel b d up tp ∈ V) (hinc : compatBool tp k = false) :
    placeRel b d up k ∉ R := by
  intro hkR
  have hne : placeRel b d up k ≠ placeRel b d up tp := by
    intro heq
    exact Finset.disjoint_left.mp h.disjVR hpar (heq ▸ hkR)
  have hne_tk : tp ≠ k := fun heq => hne (by rw [heq])
  have hdisj := h.pairDisj _ (Finset.mem_union_right V hkR) _ (Finset.mem_union_left R hpar) hne
  have hcomp : compatBool tp k = true := (placeRel_disjoint_iff b d up tp k).mp ⟨hne_tk, Brick.disjoint3D_symm hdisj⟩
  rw [hinc] at hcomp; cases hcomp

lemma face_children_indep {M : Nat} {c : UBL25Cert M} {Popped V R : Finset Brick}
    {Q : List (QItem M)} (h : ValidBFSState c Popped V Q R)
    (b : Brick) (d : Fin 4) (f : Bool) :
    IsIndepFace (Finset.univ.filter (fun k : Fin 46 => placeRel b d f k ∈ R)) := by
  intro i hi j hj hij
  have hiR : placeRel b d f i ∈ R := (Finset.mem_filter.mp hi).2
  have hjR : placeRel b d f j ∈ R := (Finset.mem_filter.mp hj).2
  have hne : placeRel b d f i ≠ placeRel b d f j := fun heq => hij (placeRel_injective b d f heq)
  have hdisj := h.pairDisj _ (Finset.mem_union_right V hiR) _ (Finset.mem_union_right V hjR) hne
  exact (placeRel_disjoint_iff b d f i j).mp ⟨hij, hdisj⟩

/-- Build the list of child `QItem`s pushed from a face subset `S : Finset (Fin 46)`,
ordered with `S.min' hne` FIRST. -/
def pushFaceItems {M : Nat} (b : Brick) (d : Fin 4) (faceDir : Bool)
    (st0 : Fin 46 → Fin M) (st1 : Fin 46 → Fin 46 → Fin M) (S : Finset (Fin 46)) : List (QItem M) :=
  if hne : S.Nonempty then
    let u := S.min' hne
    let rest := (S.erase u).sort (· ≤ ·)
    ⟨placeRel b d faceDir u, childDir d u, !faceDir, st0 u⟩ ::
      rest.map (fun j => ⟨placeRel b d faceDir j, childDir d j, !faceDir, st1 u j⟩)
  else []

lemma length_pushFaceItems {M : Nat} (b : Brick) (d : Fin 4) (faceDir : Bool)
    (st0 : Fin 46 → Fin M) (st1 : Fin 46 → Fin 46 → Fin M) (S : Finset (Fin 46)) :
    (pushFaceItems b d faceDir st0 st1 S).length = S.card := by
  unfold pushFaceItems
  split_ifs with hne
  · simp only [List.length_cons, List.length_map, Finset.length_sort]
    have hm : S.min' hne ∈ S := Finset.min'_mem S hne
    have hcard := Finset.card_erase_add_one hm
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

lemma prod_pushFaceItems {M : Nat} (w : Fin M → ℝ) (b : Brick) (d : Fin 4) (faceDir : Bool)
    (st0 : Fin 46 → Fin M) (st1 : Fin 46 → Fin 46 → Fin M) (S : Finset (Fin 46)) :
    ((pushFaceItems b d faceDir st0 st1 S).map (fun e => w e.st)).prod =
      if hne : S.Nonempty then
        w (st0 (S.min' hne)) * ∏ k ∈ S.erase (S.min' hne), w (st1 (S.min' hne) k)
      else 1 := by
  unfold pushFaceItems
  split_ifs with hne
  · simp only [List.map_cons, List.prod_cons]
    apply congrArg (w (st0 (S.min' hne)) * ·)
    have hlist_prod : ∀ (l : List (Fin 46)) (f : Fin 46 → ℝ), l.Nodup →
        (l.map f).prod = ∏ x ∈ l.toFinset, f x := by
      intro l f hnd; induction l with
      | nil => simp
      | cons a as ih =>
        have ha : a ∉ as := (List.nodup_cons.mp hnd).1
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using ha),
            ih (List.nodup_cons.mp hnd).2]
    have hnd : ((S.erase (S.min' hne)).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hto : ((S.erase (S.min' hne)).sort (· ≤ ·)).toFinset = S.erase (S.min' hne) := by
      ext x; simp
    calc ((List.map (fun (e : QItem M) => w e.st) (List.map (fun j => ({ b := placeRel b d faceDir j, d := childDir d j, upPar := !faceDir, st := st1 (S.min' hne) j } : QItem M)) ((S.erase (S.min' hne)).sort (· ≤ ·)))).prod)
      _ = (((S.erase (S.min' hne)).sort (· ≤ ·)).map (fun k => w (st1 (S.min' hne) k))).prod := by rw [List.map_map]; rfl
      _ = ∏ k ∈ ((S.erase (S.min' hne)).sort (· ≤ ·)).toFinset, w (st1 (S.min' hne) k) := hlist_prod _ _ hnd
      _ = ∏ k ∈ S.erase (S.min' hne), w (st1 (S.min' hne) k) := by rw [hto]
  · simp

lemma mem_pushFaceItems_iff {M : Nat} (b : Brick) (d : Fin 4) (faceDir : Bool)
    (st0 : Fin 46 → Fin M) (st1 : Fin 46 → Fin 46 → Fin M) (S : Finset (Fin 46)) (e : QItem M) :
    e ∈ pushFaceItems b d faceDir st0 st1 S ↔
      ∃ hne : S.Nonempty,
        (e = ⟨placeRel b d faceDir (S.min' hne), childDir d (S.min' hne), !faceDir, st0 (S.min' hne)⟩) ∨
        ∃ j ∈ S.erase (S.min' hne),
          e = ⟨placeRel b d faceDir j, childDir d j, !faceDir, st1 (S.min' hne) j⟩ := by
  unfold pushFaceItems
  split_ifs with hne
  · simp only [List.mem_cons, List.mem_map, Finset.mem_sort]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨hne, Or.inl rfl⟩
      · exact ⟨hne, Or.inr ⟨j, hj, rfl⟩⟩
    · rintro ⟨_, h1 | ⟨j, hj, rfl⟩⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, hj, rfl⟩
  · simp [hne]

lemma pushFaceItems_bricks {M : Nat} (b : Brick) (d : Fin 4) (faceDir : Bool)
    (st0 : Fin 46 → Fin M) (st1 : Fin 46 → Fin 46 → Fin M) (S : Finset (Fin 46)) :
    ((pushFaceItems b d faceDir st0 st1 S).map QItem.b).toFinset = S.image (placeRel b d faceDir) := by
  ext x
  simp only [List.mem_toFinset, List.mem_map, mem_pushFaceItems_iff, Finset.mem_image]
  constructor
  · rintro ⟨e, ⟨hne, rfl | ⟨j, hj, rfl⟩⟩, rfl⟩
    · exact ⟨S.min' hne, Finset.min'_mem S hne, rfl⟩
    · exact ⟨j, Finset.mem_of_mem_erase hj, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hne : S.Nonempty := ⟨k, hk⟩
    by_cases hku : k = S.min' hne
    · subst hku
      exact ⟨_, ⟨hne, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨hne, Or.inr ⟨k, Finset.mem_erase.mpr ⟨hku, hk⟩, rfl⟩⟩, rfl⟩


lemma pushFaceItems_getElem_zero {M : Nat} (b : Brick) (d : Fin 4) (faceDir : Bool)
    (st0 : Fin 46 → Fin M) (st1 : Fin 46 → Fin 46 → Fin M) (S : Finset (Fin 46))
    (h0 : 0 < (pushFaceItems b d faceDir st0 st1 S).length) :
    ∃ hne : S.Nonempty,
      (pushFaceItems b d faceDir st0 st1 S)[0]'h0 =
        ⟨placeRel b d faceDir (S.min' hne), childDir d (S.min' hne), !faceDir, st0 (S.min' hne)⟩ := by
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [← length_pushFaceItems b d faceDir st0 st1 S]; exact h0)
  refine ⟨hne, ?_⟩
  simp [pushFaceItems, hne]

lemma pushFaceItems_getElem_succ {M : Nat} (b : Brick) (d : Fin 4) (faceDir : Bool)
    (st0 : Fin 46 → Fin M) (st1 : Fin 46 → Fin 46 → Fin M) (S : Finset (Fin 46))
    (m : Nat) (hm : m + 1 < (pushFaceItems b d faceDir st0 st1 S).length) :
    ∃ (hne : S.Nonempty) (j : Fin 46), j ∈ S.erase (S.min' hne) ∧
      (pushFaceItems b d faceDir st0 st1 S)[m + 1]'hm =
        ⟨placeRel b d faceDir j, childDir d j, !faceDir, st1 (S.min' hne) j⟩ := by
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [← length_pushFaceItems b d faceDir st0 st1 S]; omega)
  have hm' : m < ((S.erase (S.min' hne)).sort (· ≤ ·)).length := by
    have hlen := length_pushFaceItems b d faceDir st0 st1 S
    have hcard := Finset.card_erase_add_one (Finset.min'_mem S hne)
    rw [Finset.length_sort]; omega
  refine ⟨hne, ((S.erase (S.min' hne)).sort (· ≤ ·))[m]'hm', (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hm'), ?_⟩
  simp [pushFaceItems, hne]

lemma adj_of_blockBool {v : Brick} {d : Fin 4} {up1 up2 up3 : Bool} {q j k : Fin 46}
    (hdz : (placeRel (placeRel v d up2 j) (childDir d j) up3 k).z + 1 = (placeRel v d up1 q).z ∨
           (placeRel v d up1 q).z + 1 = (placeRel (placeRel v d up2 j) (childDir d j) up3 k).z)
    (hblk : blockBool q j k = true) :
    Brick.adjacent (placeRel (placeRel v d up2 j) (childDir d j) up3 k) (placeRel v d up1 q) :=
  ⟨hdz, (placeRel_block_iff v d up2 up3 up1 q j k).mpr hblk⟩

/-- Popping the head `e` of `Q` preserves `ValidBFSState`! -/
lemma validBFS_pop_step {M : Nat} {c : UBL25Cert M}
    {Popped V R : Finset Brick} {e : QItem M} {Q_rest : List (QItem M)}
    (h : ValidBFSState c Popped V (e :: Q_rest) R) :
    let Sf := Finset.univ.filter (fun k : Fin 46 => placeRel e.b e.d (!e.upPar) k ∈ R)
    let Sp := Finset.univ.filter (fun k : Fin 46 => placeRel e.b e.d e.upPar k ∈ R)
    let New := Sf.image (placeRel e.b e.d (!e.upPar)) ∪ Sp.image (placeRel e.b e.d e.upPar)
    let Cf := pushFaceItems e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf
    let Cp := pushFaceItems e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp
    ValidBFSState c (insert e.b Popped) (V ∪ New) (Q_rest ++ Cf ++ Cp) (R \ New) := by
  intro Sf Sp New Cf Cp
  have heV : e.b ∈ V := h.qBricksInV e (List.mem_cons_self ..)
  have heD : DirMatches e.b e.d := h.qDir e (List.mem_cons_self ..)
  have hePar : placeRel e.b e.d e.upPar (c.stTp e.st) ∈ Popped := h.qParPopped e (List.mem_cons_self ..)
  have hNewSubR : New ⊆ R := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxf | hxp
    · rcases Finset.mem_image.mp hxf with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
    · rcases Finset.mem_image.mp hxp with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
  have hUnionEq : (V ∪ New) ∪ (R \ New) = V ∪ R := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((hxV | hxN) | ⟨hxR, _⟩)
      · exact Or.inl hxV
      · exact Or.inr (hNewSubR hxN)
      · exact Or.inr hxR
    · rintro (hxV | hxR)
      · exact Or.inl (Or.inl hxV)
      · by_cases hxN : x ∈ New
        · exact Or.inl (Or.inr hxN)
        · exact Or.inr ⟨hxR, hxN⟩
  have hSf_ind : IsIndepFace Sf := face_children_indep h e.b e.d (!e.upPar)
  have hSp_ind : IsIndepFace Sp := face_children_indep h e.b e.d e.upPar
  have hSp_compat : ∀ k ∈ Sp, compatBool (c.stTp e.st) k = true := by
    intro k hk
    by_contra hnc
    have hcf : compatBool (c.stTp e.st) k = false := by cases h1 : compatBool (c.stTp e.st) k <;> simp_all
    exact not_mem_R_of_incompat_par h (h.poppedSubV hePar) hcf (Finset.mem_filter.mp hk).2
  have hCf_mem : ∀ x ∈ Cf, x.b ∈ Sf.image (placeRel e.b e.d (!e.upPar)) := by
    intro x hx
    rw [← pushFaceItems_bricks e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hCp_mem : ∀ x ∈ Cp, x.b ∈ Sp.image (placeRel e.b e.d e.upPar) := by
    intro x hx
    rw [← pushFaceItems_bricks e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hBeforeShift : ∀ (idx : Nat) (w : Brick),
      BeforeInQ Popped (e :: Q_rest) (idx + 1) w →
      BeforeInQ (insert e.b Popped) (Q_rest ++ Cf ++ Cp) idx w := by
    intro idx w hw
    rcases hw with hwP | ⟨j, hj, hjlt, hjb⟩
    · exact Or.inl (Finset.mem_insert_of_mem hwP)
    · cases j with
      | zero => exact Or.inl (hjb ▸ Finset.mem_insert_self e.b Popped)
      | succ j' =>
        have hj' : j' < Q_rest.length := by simp at hj; omega
        have hj'2 : j' < (Q_rest ++ Cf ++ Cp).length := by simp; omega
        right; refine ⟨j', hj'2, by omega, ?_⟩
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj']
        simpa using hjb
  constructor
  · -- disjVR
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_union.mp hx1 with hxV | hxN
    · exact Finset.disjoint_left.mp h.disjVR hxV (Finset.mem_sdiff.mp hx2).1
    · exact (Finset.mem_sdiff.mp hx2).2 hxN
  · -- pairDisj
    rw [hUnionEq]; exact h.pairDisj
  · -- poppedSubV
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxP
    · exact Finset.mem_union_left New heV
    · exact Finset.mem_union_left New (h.poppedSubV hxP)
  · -- noAdjPopped
    intro p hp r hr hadj
    have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
    have hrNotNew : r ∉ New := (Finset.mem_sdiff.mp hr).2
    rcases Finset.mem_insert.mp hp with rfl | hpP
    · obtain ⟨up, k, hk⟩ := exists_placeRel_of_adjacent heD hadj
      apply hrNotNew
      rcases Bool.eq_or_eq_not up e.upPar with rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hrR⟩, hk.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hrR⟩, hk.symm⟩)
    · exact h.noAdjPopped p hpP r hrR hadj
  · -- qBricksInV
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hxQ | hxCf) | hxCp
    · exact Finset.mem_union_left New (h.qBricksInV x (List.mem_cons_of_mem e hxQ))
    · exact Finset.mem_union_right V (Finset.mem_union_left _ (hCf_mem x hxCf))
    · exact Finset.mem_union_right V (Finset.mem_union_right _ (hCp_mem x hxCp))
  · -- qDir
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hxQ | hxCf) | hxCp
    · exact h.qDir x (List.mem_cons_of_mem e hxQ)
    · rcases (mem_pushFaceItems_iff ..).mp hxCf with ⟨hne, rfl | ⟨j, _, rfl⟩⟩ <;>
        exact placeRel_dirMatches heD (!e.upPar) _
    · rcases (mem_pushFaceItems_iff ..).mp hxCp with ⟨hne, rfl | ⟨j, _, rfl⟩⟩ <;>
        exact placeRel_dirMatches heD e.upPar _
  · -- qParPopped
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hxQ | hxCf) | hxCp
    · exact Finset.mem_insert_of_mem (h.qParPopped x (List.mem_cons_of_mem e hxQ))
    · rcases (mem_pushFaceItems_iff ..).mp hxCf with ⟨hne, rfl | ⟨j, hj, rfl⟩⟩
      · dsimp only; rw [c.hcf0_tp, placeRel_rev heD (!e.upPar)]; exact Finset.mem_insert_self e.b Popped
      · have hne_uj : j ≠ Sf.min' hne := (Finset.mem_erase.mp hj).1
        have hlt : Sf.min' hne < j := lt_of_le_of_ne (Finset.min'_le Sf j (Finset.mem_of_mem_erase hj)) hne_uj.symm
        have hcomp : compatBool (Sf.min' hne) j = true :=
          hSf_ind _ (Finset.min'_mem Sf hne) _ (Finset.mem_of_mem_erase hj) hne_uj.symm
        dsimp only; rw [c.hcfu_tp _ _ _ hcomp hlt, placeRel_rev heD (!e.upPar)]
        exact Finset.mem_insert_self e.b Popped
    · rcases (mem_pushFaceItems_iff ..).mp hxCp with ⟨hne, rfl | ⟨j, hj, rfl⟩⟩
      · have hcomp_u : compatBool (c.stTp e.st) (Sp.min' hne) = true := hSp_compat _ (Finset.min'_mem Sp hne)
        dsimp only; rw [c.hcp0_tp _ _ hcomp_u, placeRel_rev heD e.upPar]
        exact Finset.mem_insert_self e.b Popped
      · have hne_uj : j ≠ Sp.min' hne := (Finset.mem_erase.mp hj).1
        have hlt : Sp.min' hne < j := lt_of_le_of_ne (Finset.min'_le Sp j (Finset.mem_of_mem_erase hj)) hne_uj.symm
        have hcomp_u : compatBool (c.stTp e.st) (Sp.min' hne) = true := hSp_compat _ (Finset.min'_mem Sp hne)
        have hcomp_j : compatBool (c.stTp e.st) j = true := hSp_compat _ (Finset.mem_of_mem_erase hj)
        have hcomp_uj : compatBool (Sp.min' hne) j = true :=
          hSp_ind _ (Finset.min'_mem Sp hne) _ (Finset.mem_of_mem_erase hj) hne_uj.symm
        dsimp only; rw [c.hcpu_tp _ _ _ hcomp_u hcomp_j hcomp_uj hlt, placeRel_rev heD e.upPar]
        exact Finset.mem_insert_self e.b Popped
  · -- qFF_forbid
    intro idx hidx k hbit
    by_cases h1 : idx < Q_rest.length
    · have hget : (Q_rest ++ Cf ++ Cp)[idx]'hidx = (e :: Q_rest)[idx + 1]'(by simp; omega) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]; rfl
      rw [hget] at hbit ⊢
      obtain ⟨w, hwB, hadj⟩ := h.qFF_forbid (idx + 1) (by simp; omega) k hbit
      exact ⟨w, hBeforeShift idx w hwB, hadj⟩
    · by_cases h2 : idx < Q_rest.length + Cf.length
      · have hidxCf : idx - Q_rest.length < Cf.length := by omega
        have hget : (Q_rest ++ Cf ++ Cp)[idx]'hidx = Cf[idx - Q_rest.length]'hidxCf := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [hget] at hbit ⊢
        by_cases hpos : idx - Q_rest.length = 0
        · have h0 : 0 < Cf.length := by omega
          obtain ⟨hne, heq⟩ := pushFaceItems_getElem_zero e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf h0
          have hget0 : Cf[idx - Q_rest.length]'hidxCf = Cf[0]'h0 := by simp [hpos]
          rw [hget0, heq] at hbit
          exact absurd hbit (by simp [c.hcf0_ff])
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
          have hm : m + 1 < Cf.length := by omega
          obtain ⟨hne, j, hj_mem, heq⟩ := pushFaceItems_getElem_succ e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf m hm
          have hgetm : Cf[idx - Q_rest.length]'hidxCf = Cf[m + 1]'hm := by simp [hm_eq]
          rw [hgetm, heq] at hbit ⊢
          let u := Sf.min' hne
          have hne_uj : j ≠ u := (Finset.mem_erase.mp hj_mem).1
          have hlt : u < j := lt_of_le_of_ne (Finset.min'_le Sf j (Finset.mem_of_mem_erase hj_mem)) hne_uj.symm
          have hcomp : compatBool u j = true := hSf_ind _ (Finset.min'_mem Sf hne) _ (Finset.mem_of_mem_erase hj_mem) hne_uj.symm
          have hblk : blockBool u j k = true := c.hcfu_ff (c.stTp e.st) u j k hcomp hlt hbit
          have h0Cf : 0 < Cf.length := by omega
          obtain ⟨hne0, heq0⟩ := pushFaceItems_getElem_zero e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf h0Cf
          refine ⟨placeRel e.b e.d (!e.upPar) u, Or.inr ⟨Q_rest.length, by simp; omega, by omega, ?_⟩, ?_⟩
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self]; exact congrArg QItem.b heq0
          · apply adj_of_blockBool _ hblk
            cases e.upPar <;> simp [placeRel_z]
      · have hidxCp : idx - (Q_rest.length + Cf.length) < Cp.length := by simp at hidx; omega
        have hget : (Q_rest ++ Cf ++ Cp)[idx]'hidx = Cp[idx - (Q_rest.length + Cf.length)]'hidxCp := by
          rw [List.getElem_append_right (by simp; omega)]; simp [List.length_append]
        rw [hget] at hbit ⊢
        by_cases hpos : idx - (Q_rest.length + Cf.length) = 0
        · have h0 : 0 < Cp.length := by omega
          obtain ⟨hne, heq⟩ := pushFaceItems_getElem_zero e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp h0
          have hget0 : Cp[idx - (Q_rest.length + Cf.length)]'hidxCp = Cp[0]'h0 := by simp [hpos]
          rw [hget0, heq] at hbit ⊢
          let u := Sp.min' hne
          have hcomp_u : compatBool (c.stTp e.st) u = true := hSp_compat _ (Finset.min'_mem Sp hne)
          have hblk := c.hcp0_ff (c.stTp e.st) u k hcomp_u hbit
          refine ⟨placeRel e.b e.d e.upPar (c.stTp e.st), Or.inl (Finset.mem_insert_of_mem hePar), ?_⟩
          apply adj_of_blockBool _ hblk
          cases e.upPar <;> simp [placeRel_z]
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
          have hm : m + 1 < Cp.length := by omega
          obtain ⟨hne, j, hj_mem, heq⟩ := pushFaceItems_getElem_succ e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp m hm
          have hgetm : Cp[idx - (Q_rest.length + Cf.length)]'hidxCp = Cp[m + 1]'hm := by simp [hm_eq]
          rw [hgetm, heq] at hbit ⊢
          let u := Sp.min' hne
          have hcomp_u : compatBool (c.stTp e.st) u = true := hSp_compat _ (Finset.min'_mem Sp hne)
          have hne_uj : j ≠ u := (Finset.mem_erase.mp hj_mem).1
          have hlt : u < j := lt_of_le_of_ne (Finset.min'_le Sp j (Finset.mem_of_mem_erase hj_mem)) hne_uj.symm
          have hcomp_j : compatBool (c.stTp e.st) j = true := hSp_compat _ (Finset.mem_of_mem_erase hj_mem)
          have hcomp_uj : compatBool u j = true := hSp_ind _ (Finset.min'_mem Sp hne) _ (Finset.mem_of_mem_erase hj_mem) hne_uj.symm
          rcases c.hcpu_ff (c.stTp e.st) u j k hcomp_u hcomp_j hcomp_uj hlt hbit with hblk_p | hblk_u
          · refine ⟨placeRel e.b e.d e.upPar (c.stTp e.st), Or.inl (Finset.mem_insert_of_mem hePar), ?_⟩
            apply adj_of_blockBool _ hblk_p
            cases e.upPar <;> simp [placeRel_z]
          · have h0Cp : 0 < Cp.length := by omega
            obtain ⟨hne0, heq0⟩ := pushFaceItems_getElem_zero e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp h0Cp
            refine ⟨placeRel e.b e.d e.upPar u, Or.inr ⟨Q_rest.length + Cf.length, by simp; omega, by omega, ?_⟩, ?_⟩
            · rw [List.getElem_append_right (by simp)]
              simp only [List.length_append, Nat.sub_self]; exact congrArg QItem.b heq0
            · apply adj_of_blockBool _ hblk_u
              cases e.upPar <;> simp [placeRel_z]
  · -- qPF_forbid
    intro idx hidx k hbit
    by_cases h1 : idx < Q_rest.length
    · have hget : (Q_rest ++ Cf ++ Cp)[idx]'hidx = (e :: Q_rest)[idx + 1]'(by simp; omega) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]; rfl
      rw [hget] at hbit ⊢
      rcases h.qPF_forbid (idx + 1) (by simp; omega) k hbit with hinc | ⟨w, hwB, hadj⟩
      · exact Or.inl hinc
      · exact Or.inr ⟨w, hBeforeShift idx w hwB, hadj⟩
    · by_cases h2 : idx < Q_rest.length + Cf.length
      · have hidxCf : idx - Q_rest.length < Cf.length := by omega
        have hget : (Q_rest ++ Cf ++ Cp)[idx]'hidx = Cf[idx - Q_rest.length]'hidxCf := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [hget] at hbit ⊢
        by_cases hpos : idx - Q_rest.length = 0
        · have h0 : 0 < Cf.length := by omega
          obtain ⟨hne, heq⟩ := pushFaceItems_getElem_zero e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf h0
          have hget0 : Cf[idx - Q_rest.length]'hidxCf = Cf[0]'h0 := by simp [hpos]
          rw [hget0, heq] at hbit ⊢
          let u := Sf.min' hne
          rcases c.hcf0_pf (c.stTp e.st) u k hbit with hinc | hblk_p
          · left; dsimp only; rwa [c.hcf0_tp]
          · right; refine ⟨placeRel e.b e.d e.upPar (c.stTp e.st), Or.inl (Finset.mem_insert_of_mem hePar), ?_⟩
            apply adj_of_blockBool _ hblk_p
            cases e.upPar <;> simp [placeRel_z]
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
          have hm : m + 1 < Cf.length := by omega
          obtain ⟨hne, j, hj_mem, heq⟩ := pushFaceItems_getElem_succ e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf m hm
          have hgetm : Cf[idx - Q_rest.length]'hidxCf = Cf[m + 1]'hm := by simp [hm_eq]
          rw [hgetm, heq] at hbit ⊢
          let u := Sf.min' hne
          have hne_uj : j ≠ u := (Finset.mem_erase.mp hj_mem).1
          have hlt : u < j := lt_of_le_of_ne (Finset.min'_le Sf j (Finset.mem_of_mem_erase hj_mem)) hne_uj.symm
          have hcomp : compatBool u j = true := hSf_ind _ (Finset.min'_mem Sf hne) _ (Finset.mem_of_mem_erase hj_mem) hne_uj.symm
          rcases c.hcfu_pf (c.stTp e.st) u j k hcomp hlt hbit with hinc | hblk_p | hblk_u
          · left; dsimp only; rwa [c.hcfu_tp _ _ _ hcomp hlt]
          · right; refine ⟨placeRel e.b e.d e.upPar (c.stTp e.st), Or.inl (Finset.mem_insert_of_mem hePar), ?_⟩
            apply adj_of_blockBool _ hblk_p
            cases e.upPar <;> simp [placeRel_z]
          · have h0Cf : 0 < Cf.length := by omega
            obtain ⟨hne0, heq0⟩ := pushFaceItems_getElem_zero e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf h0Cf
            right; refine ⟨placeRel e.b e.d (!e.upPar) u, Or.inr ⟨Q_rest.length, by simp; omega, by omega, ?_⟩, ?_⟩
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (le_refl _)]
              simp only [Nat.sub_self]; exact congrArg QItem.b heq0
            · apply adj_of_blockBool _ hblk_u
              cases e.upPar <;> simp [placeRel_z]
      · have hidxCp : idx - (Q_rest.length + Cf.length) < Cp.length := by simp at hidx; omega
        have hget : (Q_rest ++ Cf ++ Cp)[idx]'hidx = Cp[idx - (Q_rest.length + Cf.length)]'hidxCp := by
          rw [List.getElem_append_right (by simp; omega)]; simp [List.length_append]
        rw [hget] at hbit ⊢
        by_cases hpos : idx - (Q_rest.length + Cf.length) = 0
        · have h0 : 0 < Cp.length := by omega
          obtain ⟨hne, heq⟩ := pushFaceItems_getElem_zero e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp h0
          have hget0 : Cp[idx - (Q_rest.length + Cf.length)]'hidxCp = Cp[0]'h0 := by simp [hpos]
          rw [hget0, heq] at hbit ⊢
          let u := Sp.min' hne
          have hcomp_u : compatBool (c.stTp e.st) u = true := hSp_compat _ (Finset.min'_mem Sp hne)
          rcases c.hcp0_pf (c.stTp e.st) u k hcomp_u hbit with hinc | hblk_p
          · left; dsimp only; rwa [c.hcp0_tp _ _ hcomp_u]
          · right; refine ⟨placeRel e.b e.d e.upPar (c.stTp e.st), Or.inl (Finset.mem_insert_of_mem hePar), ?_⟩
            apply adj_of_blockBool _ hblk_p
            cases e.upPar <;> simp [placeRel_z]
        · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos
          have hm : m + 1 < Cp.length := by omega
          obtain ⟨hne, j, hj_mem, heq⟩ := pushFaceItems_getElem_succ e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp m hm
          have hgetm : Cp[idx - (Q_rest.length + Cf.length)]'hidxCp = Cp[m + 1]'hm := by simp [hm_eq]
          rw [hgetm, heq] at hbit ⊢
          let u := Sp.min' hne
          have hcomp_u : compatBool (c.stTp e.st) u = true := hSp_compat _ (Finset.min'_mem Sp hne)
          have hne_uj : j ≠ u := (Finset.mem_erase.mp hj_mem).1
          have hlt : u < j := lt_of_le_of_ne (Finset.min'_le Sp j (Finset.mem_of_mem_erase hj_mem)) hne_uj.symm
          have hcomp_j : compatBool (c.stTp e.st) j = true := hSp_compat _ (Finset.mem_of_mem_erase hj_mem)
          have hcomp_uj : compatBool u j = true := hSp_ind _ (Finset.min'_mem Sp hne) _ (Finset.mem_of_mem_erase hj_mem) hne_uj.symm
          rcases c.hcpu_pf (c.stTp e.st) u j k hcomp_u hcomp_j hcomp_uj hlt hbit with hinc | hblk_p | hblk_u
          · left; dsimp only; rwa [c.hcpu_tp _ _ _ hcomp_u hcomp_j hcomp_uj hlt]
          · right; refine ⟨placeRel e.b e.d e.upPar (c.stTp e.st), Or.inl (Finset.mem_insert_of_mem hePar), ?_⟩
            apply adj_of_blockBool _ hblk_p
            cases e.upPar <;> simp [placeRel_z]
          · have h0Cp : 0 < Cp.length := by omega
            obtain ⟨hne0, heq0⟩ := pushFaceItems_getElem_zero e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp h0Cp
            right; refine ⟨placeRel e.b e.d e.upPar u, Or.inr ⟨Q_rest.length + Cf.length, by simp; omega, by omega, ?_⟩, ?_⟩
            · rw [List.getElem_append_right (by simp)]
              simp only [List.length_append, Nat.sub_self]; exact congrArg QItem.b heq0
            · apply adj_of_blockBool _ hblk_u
              cases e.upPar <;> simp [placeRel_z]
  · -- reach
    intro r hr
    have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
    obtain ⟨s, hs, hpath⟩ := h.reach r hrR
    let Seeds' := ((Q_rest ++ Cf ++ Cp).map QItem.b).toFinset
    have hSeeds'_eq : Seeds' = (Q_rest.map QItem.b).toFinset ∪ New := by
      simp only [Seeds', List.map_append, List.toFinset_append, pushFaceItems_bricks, Cf, Cp, New]
      ext x; simp
    have hwalk : ∀ y, Relation.ReflTransGen
        (fun u v => u ∈ R ∪ ((e :: Q_rest).map QItem.b).toFinset ∧
                    v ∈ R ∪ ((e :: Q_rest).map QItem.b).toFinset ∧ Brick.adjacent u v) s y →
        y = e.b ∨ ReachableIn ((R \ New) ∪ Seeds') Seeds' y := by
      intro y hy
      induction hy with
      | refl =>
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hs
        rcases hs with rfl | hsQ
        · exact Or.inl rfl
        · right
          refine ⟨s, hSeeds'_eq ▸ Finset.mem_union_left New hsQ, Relation.ReflTransGen.refl⟩
      | @tail a b _ hab ih =>
        rcases hab with ⟨haPool, hbPool, hadj⟩
        by_cases hbSeed : b ∈ Seeds'
        · exact Or.inr ⟨b, hbSeed, Relation.ReflTransGen.refl⟩
        · by_cases hbe : b = e.b
          · exact Or.inl hbe
          · have hbR : b ∈ R := by
              rcases Finset.mem_union.mp hbPool with hbR | hbQ
              · exact hbR
              · simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at hbQ
                rcases hbQ with h1 | h2
                · exact absurd h1 hbe
                · exact absurd (hSeeds'_eq ▸ Finset.mem_union_left New h2) hbSeed
            have hbNew : b ∉ New := fun hN => hbSeed (hSeeds'_eq ▸ Finset.mem_union_right _ hN)
            have hbPool' : b ∈ (R \ New) ∪ Seeds' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbR, hbNew⟩)
            rcases ih with rfl | ⟨t, ht, hpt⟩
            · obtain ⟨up, k, hk⟩ := exists_placeRel_of_adjacent heD hadj
              exfalso; apply hbNew
              rcases Bool.eq_or_eq_not up e.upPar with rfl | rfl
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbR⟩, hk.symm⟩)
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbR⟩, hk.symm⟩)
            · have haPool' : a ∈ (R \ New) ∪ Seeds' := by
                rcases Finset.mem_union.mp haPool with haR | haQ
                · by_cases haN : a ∈ New
                  · exact Finset.mem_union_right _ (hSeeds'_eq ▸ Finset.mem_union_right _ haN)
                  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haR, haN⟩)
                · simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert] at haQ
                  rcases haQ with rfl | haQ'
                  · obtain ⟨up, k, hk⟩ := exists_placeRel_of_adjacent heD hadj
                    exfalso; apply hbNew
                    rcases Bool.eq_or_eq_not up e.upPar with rfl | rfl
                    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbR⟩, hk.symm⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbR⟩, hk.symm⟩)
                  · exact Finset.mem_union_right _ (hSeeds'_eq ▸ Finset.mem_union_left New haQ')
              exact Or.inr ⟨t, ht, Relation.ReflTransGen.tail hpt ⟨haPool', hbPool', hadj⟩⟩
    rcases hwalk r hpath with hre | hreach
    · exact absurd (hre ▸ heV) (Finset.disjoint_right.mp h.disjVR hrR)
    · exact hreach


/-- All independent subsets of `Fin 46` (irreducible to prevent `Finset.univ` unfolding). -/
irreducible_def indepFaceFinset : Finset (Finset (Fin 46)) :=
  (Finset.univ : Finset (Finset (Fin 46))).filter IsIndepFace

/-- All independent subsets of `Fin 46` avoiding forbidden bitmask `ff`. -/
irreducible_def validFreeFinset (ff : Nat) : Finset (Finset (Fin 46)) :=
  (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun S => IsIndepFace S ∧ ∀ k ∈ S, (!Nat.testBit ff k.val) = true)

/-- All independent subsets of `Fin 46` compatible with parent `tp` and avoiding `pf`. -/
irreducible_def validParFinset (tp : Fin 46) (pf : Nat) : Finset (Finset (Fin 46)) :=
  (Finset.univ : Finset (Finset (Fin 46))).filter
    (fun S => IsIndepFace S ∧ ∀ k ∈ S, (compatBool tp k && !Nat.testBit pf k.val) = true)

lemma mem_indepFaceFinset {S : Finset (Fin 46)} : S ∈ indepFaceFinset ↔ IsIndepFace S := by
  rw [indepFaceFinset_def]; simp

lemma mem_validFreeFinset {ff : Nat} {S : Finset (Fin 46)} :
    S ∈ validFreeFinset ff ↔ IsIndepFace S ∧ ∀ k ∈ S, (!Nat.testBit ff k.val) = true := by
  rw [validFreeFinset_def]; simp

lemma mem_validParFinset {tp : Fin 46} {pf : Nat} {S : Finset (Fin 46)} :
    S ∈ validParFinset tp pf ↔ IsIndepFace S ∧ ∀ k ∈ S, (compatBool tp k && !Nat.testBit pf k.val) = true := by
  rw [validParFinset_def]; simp

/-- The set of valid BFS continuations of size `≤ N`. -/
def ContSet {M : Nat} (c : UBL25Cert M)
    (Popped V : Finset Brick) (Q : List (QItem M)) (N : Nat) : Set (Finset Brick) :=
  { R | ValidBFSState c Popped V Q R ∧ R.card ≤ N }

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    {s : Finset ι} {t : ι → Finset α} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    calc ∑ a ∈ t i ∪ s.biUnion t, f a
        ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
          have := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
          have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg (fun a _ => hf a)
          linarith
      _ ≤ ∑ a ∈ t i, f a + ∑ j ∈ s, ∑ a ∈ t j, f a := by linarith

/-- Main FIFO cluster-partition induction:
for every `(Popped, V, Q, N)`, the set `ContSet c Popped V Q N` is finite and satisfies
  `∑ R ∈ ContSet, lam^(-R.card) ≤ ∏ e ∈ Q, (lam * certX c e.st)`. -/
theorem bfs_cluster_partition_bound {M : Nat} (c : UBL25Cert M)
    (hineq : ∀ s : Fin M,
      gfInt c (c.stTp s) (c.stFF s) * gpInt c (c.stTp s) (c.stPF s) * c.lamDen ≤
        c.lamNum * c.stW s * c.Q ^ 17) :
    ∀ (N : Nat) (Q : List (QItem M)) (Popped V : Finset Brick),
      ∃ hfin : (ContSet c Popped V Q N).Finite,
        ∑ R ∈ hfin.toFinset, ((certLam c) ^ R.card)⁻¹ ≤
          (Q.map (fun e => certLam c * certX c e.st)).prod := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro Q
    induction Q with
    | nil =>
      intro Popped V
      have hsub : ContSet c Popped V [] N ⊆ {∅} := by
        intro R hR; exact Set.mem_singleton_iff.mpr (validBFS_nil_empty hR.1)
      have hfin : (ContSet c Popped V [] N).Finite := (Set.finite_singleton ∅).subset hsub
      refine ⟨hfin, ?_⟩
      simp only [List.map_nil, List.prod_nil]
      calc ∑ R ∈ hfin.toFinset, ((certLam c) ^ R.card)⁻¹
          ≤ ∑ R ∈ ({∅} : Finset (Finset Brick)), ((certLam c) ^ R.card)⁻¹ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro R hR; simpa using hsub (hfin.mem_toFinset.mp hR)
            · intro R _ _; exact inv_nonneg.mpr (pow_nonneg (le_of_lt (certLam_pos c)) _)
        _ = 1 := by simp
    | cons e Q_rest ihQ =>
      intro Popped V
      let ValidF := validFreeFinset (c.stFF e.st)
      let ValidP := validParFinset (c.stTp e.st) (c.stPF e.st)
      let NewOf (Sf Sp : Finset (Fin 46)) : Finset Brick :=
        Sf.image (placeRel e.b e.d (!e.upPar)) ∪ Sp.image (placeRel e.b e.d e.upPar)
      let QNext (Sf Sp : Finset (Fin 46)) : List (QItem M) :=
        Q_rest ++ pushFaceItems e.b e.d (!e.upPar) (c.cf0 (c.stTp e.st)) (c.cfu (c.stTp e.st)) Sf ++
          pushFaceItems e.b e.d e.upPar (c.cp0 (c.stTp e.st)) (c.cpu (c.stTp e.st)) Sp
      let Pairs := (ValidF ×ˢ ValidP).filter (fun p => p.1.card + p.2.card ≤ N)
      have hIH_pair : ∀ p ∈ Pairs,
          ∃ hfin : (ContSet c (insert e.b Popped) (V ∪ NewOf p.1 p.2) (QNext p.1 p.2) (N - (p.1.card + p.2.card))).Finite,
            ∑ R' ∈ hfin.toFinset, ((certLam c) ^ R'.card)⁻¹ ≤
              ((QNext p.1 p.2).map (fun q => certLam c * certX c q.st)).prod := by
        intro ⟨Sf, Sp⟩ hp
        have hle : Sf.card + Sp.card ≤ N := (Finset.mem_filter.mp hp).2
        by_cases hzero : Sf.card + Sp.card = 0
        · have hSf0 : Sf = ∅ := Finset.card_eq_zero.mp (by omega)
          have hSp0 : Sp = ∅ := Finset.card_eq_zero.mp (by omega)
          have hQeq : QNext Sf Sp = Q_rest := by
            simp [QNext, pushFaceItems, hSf0, hSp0]
          have hNeq : N - (Sf.card + Sp.card) = N := by omega
          rw [hQeq, hNeq]
          exact ihQ (insert e.b Popped) (V ∪ NewOf Sf Sp)
        · exact ihN (N - (Sf.card + Sp.card)) (by omega) (QNext Sf Sp) (insert e.b Popped) (V ∪ NewOf Sf Sp)
      let finP := fun p hp => (hIH_pair p hp).choose
      have boundP : ∀ p hp, ∑ R' ∈ (finP p hp).toFinset, ((certLam c) ^ R'.card)⁻¹ ≤ ((QNext p.1 p.2).map (fun q => certLam c * certX c q.st)).prod := fun p hp => (hIH_pair p hp).choose_spec
      let Cover : Finset (Finset Brick) :=
        Pairs.attach.biUnion (fun ⟨p, hp⟩ => (finP p hp).toFinset.image (fun R' => NewOf p.1 p.2 ∪ R'))
      have hsub_cover : ContSet c Popped V (e :: Q_rest) N ⊆ (Cover : Set (Finset Brick)) := by
        intro R ⟨hBFS, hRcard⟩
        let Sf := Finset.univ.filter (fun k : Fin 46 => placeRel e.b e.d (!e.upPar) k ∈ R)
        let Sp := Finset.univ.filter (fun k : Fin 46 => placeRel e.b e.d e.upPar k ∈ R)
        have hSfV : Sf ∈ ValidF := by
          rw [mem_validFreeFinset]
          refine ⟨face_children_indep hBFS e.b e.d (!e.upPar), fun k hk => ?_⟩
          have hkR : placeRel e.b e.d (!e.upPar) k ∈ R := (Finset.mem_filter.mp hk).2
          cases hb : Nat.testBit (c.stFF e.st) k.val
          · rfl
          · exfalso
            obtain ⟨w, hwB, hadj⟩ := hBFS.qFF_forbid 0 (by simp) k hb
            rcases hwB with hwP | ⟨j, _, hj0, _⟩
            · exact not_mem_R_of_adj_popped hBFS hwP hadj hkR
            · omega
        have hSpV : Sp ∈ ValidP := by
          rw [mem_validParFinset]
          refine ⟨face_children_indep hBFS e.b e.d e.upPar, fun k hk => ?_⟩
          have hkR : placeRel e.b e.d e.upPar k ∈ R := (Finset.mem_filter.mp hk).2
          have heParV : placeRel e.b e.d e.upPar (c.stTp e.st) ∈ V :=
            hBFS.poppedSubV (hBFS.qParPopped e (List.mem_cons_self ..))
          have hcomp : compatBool (c.stTp e.st) k = true := by
            cases hc : compatBool (c.stTp e.st) k
            · exact absurd hkR (not_mem_R_of_incompat_par hBFS heParV hc)
            · rfl
          cases hb : Nat.testBit (c.stPF e.st) k.val
          · simp [hcomp]
          · exfalso
            rcases hBFS.qPF_forbid 0 (by simp) k hb with hinc | ⟨w, hwB, hadj⟩
            · exact absurd hkR (not_mem_R_of_incompat_par hBFS heParV hinc)
            · rcases hwB with hwP | ⟨j, _, hj0, _⟩
              · exact not_mem_R_of_adj_popped hBFS hwP hadj hkR
              · omega
        have hDisjFP : Disjoint (Sf.image (placeRel e.b e.d (!e.upPar))) (Sp.image (placeRel e.b e.d e.upPar)) := by
          rw [Finset.disjoint_left]
          intro x hxf hxp
          rcases Finset.mem_image.mp hxf with ⟨kf, _, rfl⟩
          rcases Finset.mem_image.mp hxp with ⟨kp, _, heq⟩
          have hz := congrArg Brick.z heq
          cases hup : e.upPar <;> simp [placeRel_z, hup] at hz <;> omega
        have hNewCard : (NewOf Sf Sp).card = Sf.card + Sp.card := by
          unfold NewOf
          rw [Finset.card_union_of_disjoint hDisjFP,
              Finset.card_image_of_injective _ (placeRel_injective e.b e.d (!e.upPar)),
              Finset.card_image_of_injective _ (placeRel_injective e.b e.d e.upPar)]
        have hNewSubR : NewOf Sf Sp ⊆ R := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxf | hxp
          · rcases Finset.mem_image.mp hxf with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
          · rcases Finset.mem_image.mp hxp with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
        have hCardLe : Sf.card + Sp.card ≤ N := by
          rw [← hNewCard]; exact le_trans (Finset.card_le_card hNewSubR) hRcard
        have hpMem : (Sf, Sp) ∈ Pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hSfV, hSpV⟩, hCardLe⟩
        have hStep : ValidBFSState c (insert e.b Popped) (V ∪ NewOf Sf Sp) (QNext Sf Sp) (R \ NewOf Sf Sp) :=
          validBFS_pop_step hBFS
        have hRemCard : (R \ NewOf Sf Sp).card ≤ N - (Sf.card + Sp.card) := by
          rw [Finset.card_sdiff_of_subset hNewSubR, hNewCard]; omega
        have hRemMem : R \ NewOf Sf Sp ∈ (finP (Sf, Sp) hpMem).toFinset :=
          (finP (Sf, Sp) hpMem).mem_toFinset.mpr ⟨hStep, hRemCard⟩
        simp only [Finset.mem_coe, Cover, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Finset.mem_image, Subtype.exists]
        exact ⟨(Sf, Sp), hpMem, R \ NewOf Sf Sp, hRemMem, Finset.union_sdiff_of_subset hNewSubR⟩
      have hfin : (ContSet c Popped V (e :: Q_rest) N).Finite := Cover.finite_toSet.subset hsub_cover
      refine ⟨hfin, ?_⟩
      have hlamPos : 0 < certLam c := certLam_pos c
      have hterm_nn : ∀ R : Finset Brick, 0 ≤ ((certLam c) ^ R.card)⁻¹ :=
        fun R => inv_nonneg.mpr (pow_nonneg (le_of_lt hlamPos) _)
      have hstep1 : ∑ R ∈ hfin.toFinset, ((certLam c) ^ R.card)⁻¹ ≤
          ∑ p ∈ Pairs.attach, ∑ R' ∈ (finP p.1 p.2).toFinset,
            ((certLam c) ^ (NewOf p.1.1 p.1.2 ∪ R').card)⁻¹ := by
        calc ∑ R ∈ hfin.toFinset, ((certLam c) ^ R.card)⁻¹
            ≤ ∑ R ∈ Cover, ((certLam c) ^ R.card)⁻¹ := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro R hR; exact Finset.mem_coe.mp (hsub_cover (hfin.mem_toFinset.mp hR))
              · intro R _ _; exact hterm_nn R
          _ ≤ ∑ p ∈ Pairs.attach, ∑ R ∈ (finP p.1 p.2).toFinset.image (fun R' => NewOf p.1.1 p.1.2 ∪ R'),
                ((certLam c) ^ R.card)⁻¹ :=
              sum_biUnion_le_of_nonneg (fun R => hterm_nn R)
          _ ≤ ∑ p ∈ Pairs.attach, ∑ R' ∈ (finP p.1 p.2).toFinset,
                ((certLam c) ^ (NewOf p.1.1 p.1.2 ∪ R').card)⁻¹ := by
              apply Finset.sum_le_sum
              intro p _
              exact Finset.sum_image_le_of_nonneg (fun R' _ => hterm_nn _)
      have hstep2 : ∑ p ∈ Pairs.attach, ∑ R' ∈ (finP p.1 p.2).toFinset,
            ((certLam c) ^ (NewOf p.1.1 p.1.2 ∪ R').card)⁻¹ ≤
          ∑ p ∈ Pairs.attach, ((certLam c) ^ (p.1.1.card + p.1.2.card))⁻¹ *
            ((QNext p.1.1 p.1.2).map (fun q => certLam c * certX c q.st)).prod := by
        apply Finset.sum_le_sum
        intro ⟨⟨Sf, Sp⟩, hp⟩ _
        have hDisjFP : Disjoint (Sf.image (placeRel e.b e.d (!e.upPar))) (Sp.image (placeRel e.b e.d e.upPar)) := by
          rw [Finset.disjoint_left]
          intro x hxf hxp
          rcases Finset.mem_image.mp hxf with ⟨kf, _, rfl⟩
          rcases Finset.mem_image.mp hxp with ⟨kp, _, heq⟩
          have hz := congrArg Brick.z heq
          cases hup : e.upPar <;> simp [placeRel_z, hup] at hz <;> omega
        have hNewCard : (NewOf Sf Sp).card = Sf.card + Sp.card := by
          unfold NewOf
          rw [Finset.card_union_of_disjoint hDisjFP,
              Finset.card_image_of_injective _ (placeRel_injective e.b e.d (!e.upPar)),
              Finset.card_image_of_injective _ (placeRel_injective e.b e.d e.upPar)]
        have hcongr : ∀ R' ∈ (finP (Sf, Sp) hp).toFinset,
            ((certLam c) ^ (NewOf Sf Sp ∪ R').card)⁻¹ =
              ((certLam c) ^ (Sf.card + Sp.card))⁻¹ * ((certLam c) ^ R'.card)⁻¹ := by
          intro R' hR'
          have hBFS' : ValidBFSState c (insert e.b Popped) (V ∪ NewOf Sf Sp) (QNext Sf Sp) R' :=
            ((finP (Sf, Sp) hp).mem_toFinset.mp hR').1
          have hdisj : Disjoint (NewOf Sf Sp) R' :=
            Disjoint.mono_left Finset.subset_union_right hBFS'.disjVR
          rw [Finset.card_union_of_disjoint hdisj, hNewCard, pow_add, mul_inv]
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (boundP (Sf, Sp) hp) (inv_nonneg.mpr (pow_nonneg (le_of_lt hlamPos) _))
      let wItem : QItem M → ℝ := fun q => certLam c * certX c q.st
      have hfactor_pair : ∀ (Sf Sp : Finset (Fin 46)),
          ((certLam c) ^ (Sf.card + Sp.card))⁻¹ * ((QNext Sf Sp).map wItem).prod =
          (Q_rest.map wItem).prod *
            (if hne : Sf.Nonempty then
              certX c (c.cf0 (c.stTp e.st) (Sf.min' hne)) *
                ∏ k ∈ Sf.erase (Sf.min' hne), certX c (c.cfu (c.stTp e.st) (Sf.min' hne) k)
            else 1) *
            (if hne : Sp.Nonempty then
              certX c (c.cp0 (c.stTp e.st) (Sp.min' hne)) *
                ∏ k ∈ Sp.erase (Sp.min' hne), certX c (c.cpu (c.stTp e.st) (Sp.min' hne) k)
            else 1) := by
        intro Sf Sp
        have hprod_scale : ∀ (L : List (QItem M)),
            (L.map wItem).prod = (certLam c) ^ L.length * (L.map (fun q => certX c q.st)).prod := by
          intro L; induction L with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, wItem, ih]
            ring
        simp only [QNext, List.map_append, List.prod_append]
        rw [hprod_scale (pushFaceItems e.b e.d (!e.upPar) _ _ Sf),
            hprod_scale (pushFaceItems e.b e.d e.upPar _ _ Sp),
            length_pushFaceItems, length_pushFaceItems,
            prod_pushFaceItems (certX c), prod_pushFaceItems (certX c)]
        have hne_f : (certLam c) ^ Sf.card ≠ 0 := pow_ne_zero _ (ne_of_gt hlamPos)
        have hne_p : (certLam c) ^ Sp.card ≠ 0 := pow_ne_zero _ (ne_of_gt hlamPos)
        generalize (if hne : Sf.Nonempty then certX c (c.cf0 (c.stTp e.st) (Sf.min' hne)) * ∏ k ∈ Sf.erase (Sf.min' hne), certX c (c.cfu (c.stTp e.st) (Sf.min' hne) k) else 1) = A
        generalize (if hne : Sp.Nonempty then certX c (c.cp0 (c.stTp e.st) (Sp.min' hne)) * ∏ k ∈ Sp.erase (Sp.min' hne), certX c (c.cpu (c.stTp e.st) (Sp.min' hne) k) else 1) = B
        rw [pow_add, mul_inv]
        have h1 : (certLam c ^ Sf.card)⁻¹ * (certLam c ^ Sp.card)⁻¹ * ((List.map wItem Q_rest).prod * (certLam c ^ Sf.card * A) * (certLam c ^ Sp.card * B)) =
            (List.map wItem Q_rest).prod * A * B * ((certLam c ^ Sf.card)⁻¹ * certLam c ^ Sf.card) * ((certLam c ^ Sp.card)⁻¹ * certLam c ^ Sp.card) := by ring
        rw [h1, inv_mul_cancel₀ hne_f, inv_mul_cancel₀ hne_p, mul_one, mul_one]
      have hprodQ_nn : 0 ≤ (Q_rest.map wItem).prod := by
        apply List.prod_nonneg
        intro x hx; rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
        exact mul_nonneg (le_of_lt hlamPos) (le_of_lt (certX_pos c q.st))
      have htermF_nn : ∀ Sf : Finset (Fin 46), 0 ≤
          (if hne : Sf.Nonempty then
            certX c (c.cf0 (c.stTp e.st) (Sf.min' hne)) *
              ∏ k ∈ Sf.erase (Sf.min' hne), certX c (c.cfu (c.stTp e.st) (Sf.min' hne) k)
          else 1) := by
        intro Sf; split_ifs with hne
        · exact mul_nonneg (le_of_lt (certX_pos c _)) (Finset.prod_nonneg (fun k _ => le_of_lt (certX_pos c _)))
        · exact zero_le_one
      have htermP_nn : ∀ Sp : Finset (Fin 46), 0 ≤
          (if hne : Sp.Nonempty then
            certX c (c.cp0 (c.stTp e.st) (Sp.min' hne)) *
              ∏ k ∈ Sp.erase (Sp.min' hne), certX c (c.cpu (c.stTp e.st) (Sp.min' hne) k)
          else 1) := by
        intro Sp; split_ifs with hne
        · exact mul_nonneg (le_of_lt (certX_pos c _)) (Finset.prod_nonneg (fun k _ => le_of_lt (certX_pos c _)))
        · exact zero_le_one
      calc ∑ R ∈ hfin.toFinset, ((certLam c) ^ R.card)⁻¹
          ≤ ∑ p ∈ Pairs.attach, ((certLam c) ^ (p.1.1.card + p.1.2.card))⁻¹ *
              ((QNext p.1.1 p.1.2).map wItem).prod := le_trans hstep1 hstep2
        _ = ∑ p ∈ Pairs, ((certLam c) ^ (p.1.card + p.2.card))⁻¹ * ((QNext p.1 p.2).map wItem).prod :=
              Finset.sum_attach Pairs (fun p => ((certLam c) ^ (p.1.card + p.2.card))⁻¹ * ((QNext p.1 p.2).map wItem).prod)
        _ ≤ ∑ p ∈ ValidF ×ˢ ValidP, ((certLam c) ^ (p.1.card + p.2.card))⁻¹ * ((QNext p.1 p.2).map wItem).prod := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro p _ _
              rw [hfactor_pair p.1 p.2]
              exact mul_nonneg (mul_nonneg hprodQ_nn (htermF_nn p.1)) (htermP_nn p.2)
        _ = (Q_rest.map wItem).prod *
              (((gfInt c (c.stTp e.st) (c.stFF e.st) : ℝ) / (c.Q : ℝ) ^ 9) *
               ((gpInt c (c.stTp e.st) (c.stPF e.st) : ℝ) / (c.Q : ℝ) ^ 9)) := by
              rw [Finset.sum_product]
              let fTerm (Sf : Finset (Fin 46)) : ℝ :=
                if hne : Sf.Nonempty then
                  certX c (c.cf0 (c.stTp e.st) (Sf.min' hne)) *
                    ∏ k ∈ Sf.erase (Sf.min' hne), certX c (c.cfu (c.stTp e.st) (Sf.min' hne) k)
                else 1
              let pTerm (Sp : Finset (Fin 46)) : ℝ :=
                if hne : Sp.Nonempty then
                  certX c (c.cp0 (c.stTp e.st) (Sp.min' hne)) *
                    ∏ k ∈ Sp.erase (Sp.min' hne), certX c (c.cpu (c.stTp e.st) (Sp.min' hne) k)
                else 1
              have hinner : ∀ Sf ∈ ValidF,
                  ∑ Sp ∈ ValidP, ((certLam c) ^ (Sf.card + Sp.card))⁻¹ * ((QNext Sf Sp).map wItem).prod =
                    (Q_rest.map wItem).prod * (fTerm Sf * ∑ Sp ∈ ValidP, pTerm Sp) := by
                intro Sf _
                have h1 : ∀ Sp ∈ ValidP,
                    ((certLam c) ^ (Sf.card + Sp.card))⁻¹ * ((QNext Sf Sp).map wItem).prod =
                      ((Q_rest.map wItem).prod * fTerm Sf) * pTerm Sp :=
                  fun Sp _ => hfactor_pair Sf Sp
                rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, mul_assoc]
              rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Finset.sum_mul]
              apply congrArg ((Q_rest.map wItem).prod * ·)
              simp only [ValidF, ValidP, validFreeFinset_def, validParFinset_def, fTerm, pTerm]
              rw [gfInt_div_eq, gpInt_div_eq]
        _ ≤ (Q_rest.map wItem).prod * (certLam c * certX c e.st) :=
              mul_le_mul_of_nonneg_left (cert_prod_le c e.st (hineq e.st)) hprodQ_nn
        _ = ((e :: Q_rest).map wItem).prod := by
              simp only [List.map_cons, List.prod_cons, wItem]; ring

/-- Root initialization + final Upper Bound theorem:
any valid `UBL25Cert M` satisfying `hineq` implies both Fekete convergence of `a(n)^(1/n)` to
`legoMu` and the explicit upper bound `legoMu ≤ (c.lamNum : ℝ) / c.lamDen`! -/
theorem legoMu_le_of_cert {M : Nat} (c : UBL25Cert M)
    (hineq : ∀ s : Fin M,
      gfInt c (c.stTp s) (c.stFF s) * gpInt c (c.stTp s) (c.stPF s) * c.lamDen ≤
        c.lamNum * c.stW s * c.Q ^ 17) :
    Filter.Tendsto (fun n : ℕ => (legoCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds legoMu) ∧
      legoMu ≤ certLam c := by
  have hlamPos : 0 < certLam c := certLam_pos c
  let Indep := indepFaceFinset
  let C_face : ℝ := ∑ S ∈ Indep, ∏ k ∈ S, certX c (c.rootSt k)
  have hCface_pos : 0 < C_face := by
    have h0 : (∅ : Finset (Fin 46)) ∈ Indep := by
      rw [mem_indepFaceFinset]; intro i hi; simp at hi
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ∏ k ∈ (∅ : Finset (Fin 46)), certX c (c.rootSt k) := by simp
      _ ≤ ∑ S ∈ Indep, ∏ k ∈ S, certX c (c.rootSt k) :=
          Finset.single_le_sum (f := fun S => ∏ k ∈ S, certX c (c.rootSt k))
            (fun S _ => Finset.prod_nonneg (fun k _ => le_of_lt (certX_pos c _))) h0
  let C_tot : ℝ := (C_face * C_face) / certLam c
  have hCtot_pos : 0 < C_tot := div_pos (mul_pos hCface_pos hCface_pos) hlamPos
  have hExpUB : ∀ n : ℕ, 1 ≤ n → (rootedCount n : ℝ) ≤ C_tot * (certLam c) ^ n := by
    intro n hn
    let V0 (Su Sd : Finset (Fin 46)) : Finset Brick :=
      insert Brick.base (Su.image (placeRel Brick.base 0 true) ∪ Sd.image (placeRel Brick.base 0 false))
    let Q0 (Su Sd : Finset (Fin 46)) : List (QItem M) :=
      pushFaceItems Brick.base 0 true c.rootSt (fun _ j => c.rootSt j) Su ++
        pushFaceItems Brick.base 0 false c.rootSt (fun _ j => c.rootSt j) Sd
    let Pairs := (Indep ×ˢ Indep).filter (fun p => p.1.card + p.2.card + 1 ≤ n)
    have hIH_root : ∀ p ∈ Pairs,
        ∃ hfin : (ContSet c {Brick.base} (V0 p.1 p.2) (Q0 p.1 p.2) (n - 1 - (p.1.card + p.2.card))).Finite,
          ∑ R ∈ hfin.toFinset, ((certLam c) ^ R.card)⁻¹ ≤
            ((Q0 p.1 p.2).map (fun q => certLam c * certX c q.st)).prod :=
      fun p _ => bfs_cluster_partition_bound c hineq (n - 1 - (p.1.card + p.2.card)) (Q0 p.1 p.2) {Brick.base} (V0 p.1 p.2)
    let finR := fun p hp => (hIH_root p hp).choose
    have boundR : ∀ p hp, ∑ R ∈ (finR p hp).toFinset, ((certLam c) ^ R.card)⁻¹ ≤ ((Q0 p.1 p.2).map (fun q => certLam c * certX c q.st)).prod := fun p hp => (hIH_root p hp).choose_spec
    let Cover : Finset (Finset Brick) :=
      Pairs.attach.biUnion (fun ⟨p, hp⟩ => (finR p hp).toFinset.image (fun R => V0 p.1 p.2 ∪ R))
    have hRootSub : { B : Finset Brick | IsRootedBuilding B ∧ B.card = n } ⊆ (Cover : Set (Finset Brick)) := by
      intro B ⟨⟨hValid, hBaseIn, _, _⟩, hBcard⟩
      let Su := Finset.univ.filter (fun k : Fin 46 => placeRel Brick.base 0 true k ∈ B)
      let Sd := Finset.univ.filter (fun k : Fin 46 => placeRel Brick.base 0 false k ∈ B)
      have hBaseD : DirMatches Brick.base 0 := rfl
      have hSuInd : IsIndepFace Su := by
        intro i hi j hj hij
        have hiB := (Finset.mem_filter.mp hi).2
        have hjB := (Finset.mem_filter.mp hj).2
        have hne : placeRel Brick.base 0 true i ≠ placeRel Brick.base 0 true j :=
          fun heq => hij (placeRel_injective Brick.base 0 true heq)
        exact (placeRel_disjoint_iff Brick.base 0 true i j).mp ⟨hij, hValid.2.1 _ hiB _ hjB hne⟩
      have hSdInd : IsIndepFace Sd := by
        intro i hi j hj hij
        have hiB := (Finset.mem_filter.mp hi).2
        have hjB := (Finset.mem_filter.mp hj).2
        have hne : placeRel Brick.base 0 false i ≠ placeRel Brick.base 0 false j :=
          fun heq => hij (placeRel_injective Brick.base 0 false heq)
        exact (placeRel_disjoint_iff Brick.base 0 false i j).mp ⟨hij, hValid.2.1 _ hiB _ hjB hne⟩
      have hV0SubB : V0 Su Sd ⊆ B := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact hBaseIn
        · rcases Finset.mem_union.mp hxU with hxu | hxd
          · rcases Finset.mem_image.mp hxu with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
          · rcases Finset.mem_image.mp hxd with ⟨k, hk, rfl⟩; exact (Finset.mem_filter.mp hk).2
      have hDisjUD : Disjoint (Su.image (placeRel Brick.base 0 true)) (Sd.image (placeRel Brick.base 0 false)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k2, _, heq⟩
        have hz := congrArg Brick.z heq; simp [placeRel_z] at hz; omega
      have hBaseNotUD : Brick.base ∉ Su.image (placeRel Brick.base 0 true) ∪ Sd.image (placeRel Brick.base 0 false) := by
        intro hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨k, _, heq⟩
          have hz := congrArg Brick.z heq; simp [placeRel_z, Brick.base] at hz
        · rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
          have hz := congrArg Brick.z heq; simp [placeRel_z, Brick.base] at hz
      have hV0Card : (V0 Su Sd).card = Su.card + Sd.card + 1 := by
        unfold V0
        rw [Finset.card_insert_of_notMem hBaseNotUD, Finset.card_union_of_disjoint hDisjUD,
            Finset.card_image_of_injective _ (placeRel_injective Brick.base 0 true),
            Finset.card_image_of_injective _ (placeRel_injective Brick.base 0 false)]
      have hCardLe : Su.card + Sd.card + 1 ≤ n := by
        rw [← hV0Card, ← hBcard]; exact Finset.card_le_card hV0SubB
      have hpMem : (Su, Sd) ∈ Pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_indepFaceFinset.mpr hSuInd,
          mem_indepFaceFinset.mpr hSdInd⟩, hCardLe⟩
      let R0 := B \ V0 Su Sd
      have hUnionEq : V0 Su Sd ∪ R0 = B := Finset.union_sdiff_of_subset hV0SubB
      have hQ0Bricks : ((Q0 Su Sd).map QItem.b).toFinset =
          Su.image (placeRel Brick.base 0 true) ∪ Sd.image (placeRel Brick.base 0 false) := by
        simp [Q0, List.map_append, List.toFinset_append, pushFaceItems_bricks]
      have hBFS0 : ValidBFSState c {Brick.base} (V0 Su Sd) (Q0 Su Sd) R0 := by
        constructor
        · exact Finset.disjoint_sdiff
        · rw [hUnionEq]; exact hValid.2.1
        · intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_insert_self ..
        · intro p hp r hr hadj
          rw [Finset.mem_singleton] at hp; subst hp
          have hrB : r ∈ B := (Finset.mem_sdiff.mp hr).1
          have hrNotV0 : r ∉ V0 Su Sd := (Finset.mem_sdiff.mp hr).2
          obtain ⟨up, k, hk⟩ := exists_placeRel_of_adjacent hBaseD hadj
          apply hrNotV0
          apply Finset.mem_insert_of_mem
          cases up
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hrB⟩, hk.symm⟩)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hrB⟩, hk.symm⟩)
        · intro e he
          have heb : e.b ∈ ((Q0 Su Sd).map QItem.b).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
          rw [hQ0Bricks] at heb
          exact Finset.mem_insert_of_mem heb
        · intro e he
          rcases List.mem_append.mp he with heu | hed
          · rcases (mem_pushFaceItems_iff ..).mp heu with ⟨_, rfl | ⟨_, _, rfl⟩⟩ <;>
              exact placeRel_dirMatches hBaseD true _
          · rcases (mem_pushFaceItems_iff ..).mp hed with ⟨_, rfl | ⟨_, _, rfl⟩⟩ <;>
              exact placeRel_dirMatches hBaseD false _
        · intro e he
          rcases List.mem_append.mp he with heu | hed
          · rcases (mem_pushFaceItems_iff ..).mp heu with ⟨_, rfl | ⟨_, _, rfl⟩⟩ <;>
              (dsimp only; rw [c.hroot_tp, placeRel_rev hBaseD true]; exact Finset.mem_singleton_self _)
          · rcases (mem_pushFaceItems_iff ..).mp hed with ⟨_, rfl | ⟨_, _, rfl⟩⟩ <;>
              (dsimp only; rw [c.hroot_tp, placeRel_rev hBaseD false]; exact Finset.mem_singleton_self _)
        · intro idx hidx k hbit
          have he : (Q0 Su Sd)[idx]'hidx ∈ Q0 Su Sd := List.getElem_mem hidx
          rcases List.mem_append.mp he with heu | hed
          · rcases (mem_pushFaceItems_iff ..).mp heu with ⟨_, h1 | ⟨_, _, h2⟩⟩
            · rw [h1] at hbit; exact absurd hbit (by simp [c.hroot_ff])
            · rw [h2] at hbit; exact absurd hbit (by simp [c.hroot_ff])
          · rcases (mem_pushFaceItems_iff ..).mp hed with ⟨_, h1 | ⟨_, _, h2⟩⟩
            · rw [h1] at hbit; exact absurd hbit (by simp [c.hroot_ff])
            · rw [h2] at hbit; exact absurd hbit (by simp [c.hroot_ff])
        · intro idx hidx k hbit
          left
          have he : (Q0 Su Sd)[idx]'hidx ∈ Q0 Su Sd := List.getElem_mem hidx
          rcases List.mem_append.mp he with heu | hed
          · rcases (mem_pushFaceItems_iff ..).mp heu with ⟨_, h1 | ⟨_, _, h2⟩⟩
            · rw [h1] at hbit ⊢; dsimp only at hbit ⊢; rw [c.hroot_tp]; exact c.hroot_pf _ k hbit
            · rw [h2] at hbit ⊢; dsimp only at hbit ⊢; rw [c.hroot_tp]; exact c.hroot_pf _ k hbit
          · rcases (mem_pushFaceItems_iff ..).mp hed with ⟨_, h1 | ⟨_, _, h2⟩⟩
            · rw [h1] at hbit ⊢; dsimp only at hbit ⊢; rw [c.hroot_tp]; exact c.hroot_pf _ k hbit
            · rw [h2] at hbit ⊢; dsimp only at hbit ⊢; rw [c.hroot_tp]; exact c.hroot_pf _ k hbit
        · intro r hr
          have hrB : r ∈ B := (Finset.mem_sdiff.mp hr).1
          have hrNotBase : r ≠ Brick.base := fun heq => (Finset.mem_sdiff.mp hr).2 (heq ▸ Finset.mem_insert_self ..)
          have hconn := hValid.2.2 Brick.base hBaseIn r hrB
          let Seeds0 := ((Q0 Su Sd).map QItem.b).toFinset
          have hPoolEq : R0 ∪ Seeds0 = B.erase Brick.base := by
            let UD := Su.image (placeRel Brick.base 0 true) ∪ Sd.image (placeRel Brick.base 0 false)
            have hS0 : Seeds0 = UD := hQ0Bricks
            have hV0 : V0 Su Sd = insert Brick.base UD := rfl
            rw [hS0]
            ext x; simp only [R0, hV0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (⟨hxB, hxNot⟩ | hxUD)
              · exact ⟨fun h => hxNot (Or.inl h), hxB⟩
              · exact ⟨fun h => by subst h; exact hBaseNotUD hxUD, hV0SubB (Finset.mem_insert_of_mem hxUD)⟩
            · rintro ⟨hxNe, hxB⟩
              by_cases hxUD : x ∈ UD
              · exact Or.inr hxUD
              · exact Or.inl ⟨hxB, by rintro (rfl | h); exact hxNe rfl; exact hxUD h⟩
          have hwalk : ∀ y, Relation.ReflTransGen
              (fun u v => u ∈ B ∧ v ∈ B ∧ Brick.adjacent u v) Brick.base y →
              y = Brick.base ∨ ReachableIn (R0 ∪ Seeds0) Seeds0 y := by
            intro y hy
            induction hy with
            | refl => exact Or.inl rfl
            | @tail a b _ hab ih =>
              rcases hab with ⟨haB, hbB, hadj⟩
              by_cases hbb : b = Brick.base
              · exact Or.inl hbb
              · have hbPool : b ∈ R0 ∪ Seeds0 := hPoolEq ▸ Finset.mem_erase.mpr ⟨hbb, hbB⟩
                rcases ih with rfl | ⟨t, ht, hpt⟩
                · obtain ⟨up, k, hk⟩ := exists_placeRel_of_adjacent hBaseD hadj
                  have hbSeed : b ∈ Seeds0 := by
                    simp only [Seeds0, hQ0Bricks]
                    cases up
                    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbB⟩, hk.symm⟩)
                    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbB⟩, hk.symm⟩)
                  exact Or.inr ⟨b, hbSeed, Relation.ReflTransGen.refl⟩
                · by_cases hab' : a = Brick.base
                  · subst hab'
                    obtain ⟨up, k, hk⟩ := exists_placeRel_of_adjacent hBaseD hadj
                    have hbSeed : b ∈ Seeds0 := by
                      simp only [Seeds0, hQ0Bricks]
                      cases up
                      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbB⟩, hk.symm⟩)
                      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hbB⟩, hk.symm⟩)
                    exact Or.inr ⟨b, hbSeed, Relation.ReflTransGen.refl⟩
                  · have haPool : a ∈ R0 ∪ Seeds0 := hPoolEq ▸ Finset.mem_erase.mpr ⟨hab', haB⟩
                    exact Or.inr ⟨t, ht, Relation.ReflTransGen.tail hpt ⟨haPool, hbPool, hadj⟩⟩
          exact (hwalk r hconn).resolve_left hrNotBase
      have hR0Card : R0.card ≤ n - 1 - (Su.card + Sd.card) := by
        have hcard : R0.card = B.card - (V0 Su Sd).card := Finset.card_sdiff_of_subset hV0SubB
        rw [hBcard, hV0Card] at hcard; omega
      have hR0Mem : R0 ∈ (finR (Su, Sd) hpMem).toFinset :=
        (finR (Su, Sd) hpMem).mem_toFinset.mpr ⟨hBFS0, hR0Card⟩
      simp only [Finset.mem_coe, Cover, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_image, Subtype.exists]
      exact ⟨(Su, Sd), hpMem, R0, hR0Mem, hUnionEq⟩
    let S_n := (finite_rootedBuildings n).toFinset
    have hcount_eq : (rootedCount n : ℝ) = (S_n.card : ℝ) := by
      unfold rootedCount
      rw [Set.ncard_eq_toFinset_card _ (finite_rootedBuildings n)]
    have hS_sub : S_n ⊆ Cover := by
      intro B hB
      exact Finset.mem_coe.mp (hRootSub ((finite_rootedBuildings n).mem_toFinset.mp hB))
    have hsum_bound : (S_n.card : ℝ) * ((certLam c) ^ (n - 1))⁻¹ ≤ C_face * C_face := by
      have h1 : (S_n.card : ℝ) * ((certLam c) ^ (n - 1))⁻¹ =
          ∑ B ∈ S_n, ((certLam c) ^ (B.card - 1))⁻¹ := by
        rw [Finset.sum_congr rfl (fun B hB => by
          have hBc : B.card = n := ((finite_rootedBuildings n).mem_toFinset.mp hB).2
          rw [hBc]), Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      have hnn : ∀ B : Finset Brick, 0 ≤ ((certLam c) ^ (B.card - 1))⁻¹ :=
        fun B => inv_nonneg.mpr (pow_nonneg (le_of_lt hlamPos) _)
      calc ∑ B ∈ S_n, ((certLam c) ^ (B.card - 1))⁻¹
          ≤ ∑ B ∈ Cover, ((certLam c) ^ (B.card - 1))⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun B _ _ => hnn B)
        _ ≤ ∑ p ∈ Pairs.attach, ∑ B ∈ (finR p.1 p.2).toFinset.image (fun R => V0 p.1.1 p.1.2 ∪ R),
              ((certLam c) ^ (B.card - 1))⁻¹ :=
              sum_biUnion_le_of_nonneg (fun B => hnn B)
        _ ≤ ∑ p ∈ Pairs.attach, ∑ R ∈ (finR p.1 p.2).toFinset,
              ((certLam c) ^ ((V0 p.1.1 p.1.2 ∪ R).card - 1))⁻¹ := by
              apply Finset.sum_le_sum; intro p _
              exact Finset.sum_image_le_of_nonneg (fun R _ => hnn _)
        _ ≤ ∑ p ∈ Pairs.attach, ((certLam c) ^ (p.1.1.card + p.1.2.card))⁻¹ *
              ((Q0 p.1.1 p.1.2).map (fun q => certLam c * certX c q.st)).prod := by
              apply Finset.sum_le_sum
              intro ⟨⟨Su, Sd⟩, hp⟩ _
              have hDisjUD : Disjoint (Su.image (placeRel Brick.base 0 true)) (Sd.image (placeRel Brick.base 0 false)) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                rcases Finset.mem_image.mp h1 with ⟨k1, _, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨k2, _, heq⟩
                have hz := congrArg Brick.z heq; simp [placeRel_z] at hz; omega
              have hBaseNotUD : Brick.base ∉ Su.image (placeRel Brick.base 0 true) ∪ Sd.image (placeRel Brick.base 0 false) := by
                intro hx
                rcases Finset.mem_union.mp hx with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨k, _, heq⟩
                  have hz := congrArg Brick.z heq; simp [placeRel_z, Brick.base] at hz
                · rcases Finset.mem_image.mp h2 with ⟨k, _, heq⟩
                  have hz := congrArg Brick.z heq; simp [placeRel_z, Brick.base] at hz
              have hV0Card : (V0 Su Sd).card = Su.card + Sd.card + 1 := by
                unfold V0
                rw [Finset.card_insert_of_notMem hBaseNotUD, Finset.card_union_of_disjoint hDisjUD,
                    Finset.card_image_of_injective _ (placeRel_injective Brick.base 0 true),
                    Finset.card_image_of_injective _ (placeRel_injective Brick.base 0 false)]
              have hcongr : ∀ R ∈ (finR (Su, Sd) hp).toFinset,
                  ((certLam c) ^ ((V0 Su Sd ∪ R).card - 1))⁻¹ =
                    ((certLam c) ^ (Su.card + Sd.card))⁻¹ * ((certLam c) ^ R.card)⁻¹ := by
                intro R hR
                have hBFS := ((finR (Su, Sd) hp).mem_toFinset.mp hR).1
                rw [Finset.card_union_of_disjoint hBFS.disjVR, hV0Card,
                    show Su.card + Sd.card + 1 + R.card - 1 = Su.card + Sd.card + R.card by omega,
                    pow_add, mul_inv]
              rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (boundR (Su, Sd) hp) (inv_nonneg.mpr (pow_nonneg (le_of_lt hlamPos) _))
        _ = ∑ p ∈ Pairs, (∏ k ∈ p.1, certX c (c.rootSt k)) * (∏ k ∈ p.2, certX c (c.rootSt k)) := by
              rw [Finset.sum_attach Pairs (fun p => ((certLam c) ^ (p.1.card + p.2.card))⁻¹ * ((Q0 p.1 p.2).map (fun q => certLam c * certX c q.st)).prod)]
              apply Finset.sum_congr rfl
              intro ⟨Su, Sd⟩ _
              have hprod_scale : ∀ (L : List (QItem M)),
                  (L.map (fun q => certLam c * certX c q.st)).prod =
                    (certLam c) ^ L.length * (L.map (fun q => certX c q.st)).prod := by
                intro L; induction L with
                | nil => simp
                | cons q qs ih => simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]; ring
              have hroot_prod : ∀ (faceDir : Bool) (S : Finset (Fin 46)),
                  ((pushFaceItems Brick.base 0 faceDir c.rootSt (fun _ j => c.rootSt j) S).map (fun q => certX c q.st)).prod =
                    ∏ k ∈ S, certX c (c.rootSt k) := by
                intro faceDir S
                rw [prod_pushFaceItems (certX c)]
                split_ifs with hne
                · exact Finset.mul_prod_erase S (fun k => certX c (c.rootSt k)) (Finset.min'_mem S hne)
                · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
              simp only [Q0, List.map_append, List.prod_append]
              rw [hprod_scale, hprod_scale, length_pushFaceItems, length_pushFaceItems,
                  hroot_prod true Su, hroot_prod false Sd, pow_add]
              field_simp [ne_of_gt hlamPos]
        _ ≤ ∑ p ∈ Indep ×ˢ Indep, (∏ k ∈ p.1, certX c (c.rootSt k)) * (∏ k ∈ p.2, certX c (c.rootSt k)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro p _ _
              exact mul_nonneg (Finset.prod_nonneg (fun k _ => le_of_lt (certX_pos c _)))
                (Finset.prod_nonneg (fun k _ => le_of_lt (certX_pos c _)))
        _ = C_face * C_face := by
              rw [Finset.sum_product, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro Su _
              dsimp only; rw [← Finset.mul_sum]
    rw [hcount_eq]
    have hpow_pos : 0 < (certLam c) ^ (n - 1) := pow_pos hlamPos (n - 1)
    have hmul := mul_le_mul_of_nonneg_right hsum_bound (le_of_lt hpow_pos)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow_pos), mul_one] at hmul
    have hpow_n : (certLam c) ^ n = (certLam c) ^ (n - 1) * certLam c := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    unfold C_tot
    rw [hpow_n, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt hlamPos)]
    exact hmul
  have hTend := tendsto_legoMu_of_exp_ub hCtot_pos hlamPos hExpUB
  exact ⟨hTend.2.2, hTend.1⟩

end LegoMu
