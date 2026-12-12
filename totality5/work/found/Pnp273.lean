/-
  T330 piece 273. found/Pnp273 -- the succinct tableau: every window clause is computed from its
  short binary index (route W, step W2).

  The index of the window clause scl delta k W t j b p (Pnp237) is
  idx L t j W b p = enc (binB L t) (enc (binB L j) (enc (binB L W) (enc 1^b p))): the time, the
  cell and the width in L-bit binary, the output bit b in unary and the neighbourhood pattern p
  (3k bits). The map clF computes from the index the three read blocks (Pnp269 cf_mcat with the
  literal pieces of Pnp270; the left cell by Pnp272, the right cell by inc) and the written
  literal (the rule bit by the table lookup of Pnp271). Its run time is polynomial in the index
  length, i.e. in L + k for a fixed rule, whereas the tableau has about T * W * k * 2^(3k)
  clauses. Every clause of Pnp9.windows is clF of an index (succinct_windows).
    * idx, IdxP, dp_len, readers, clF, cf_clF, clF_val, succinct_windows.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp272
import found.Pnp237

namespace Found.Pnp273

open Found.Pnp9 (pow2 V leftIdx readV nbV windows)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_mono)
open Found.Owf222 (cf_nil)
open Found.Owf226 (IsTupF sEk cf_proj cf_sEk)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf275 (cf_dp2)
open Found.Owf295 (val)
open Found.Owf308 (inc cf_inc binB)
open Found.Pnp8 (wc allBits InL)
open Found.Pnp237 (Mem scl windows_succ)
open Found.Pnp240 (dp0)
open Found.Pnp253 (trk)
open Found.Pnp269 (mcat cf_mcat)
open Found.Pnp270 (encCl litP pcB cf_pcB wc_app block_enc)
open Found.Pnp271 (tblT cf_look look_val)
open Found.Pnp272 (leftB leftB_val cf_leftB)

section
variable (delta : List Bool -> Nat -> Bool) (k L : Nat)

def idx (t j W b : Nat) (p : List Bool) : List Bool :=
  enc (binB L t) (enc (binB L j) (enc (binB L W) (enc (tr b) p)))

def IdxP (z : List Bool) : Prop :=
  Exists fun t : Nat => Exists fun j : Nat => Exists fun W : Nat => Exists fun b : Nat => Exists fun p : List Bool =>
    z = idx L t j W b p /\ j + 1 <= pow2 L /\ b < k /\ p.length = k + (k + k)

def Tb (z : List Bool) : List Bool := pk 0 z
def Jb (z : List Bool) : List Bool := pk 1 z
def Wb (z : List Bool) : List Bool := pk 2 z
def Bu (z : List Bool) : List Bool := pk 3 z
def Pp (z : List Bool) : List Bool := sEk 4 z

def TBL : List Bool := tblT delta (k + (k + k)) k 0 (pow2 (k + (k + k)))

/-- The clause code computed from the index. -/
def clF (z : List Bool) : List Bool :=
  mcat pcB (enc (Tb z) (enc (leftB L (Wb z) (Jb z)) [])) (Pp z) 0 k ++
    (mcat pcB (enc (Tb z) (enc (Jb z) [])) (dp k (Pp z)) 0 k ++
      (mcat pcB (enc (Tb z) (enc (inc (Jb z)) [])) (dp k (dp k (Pp z))) 0 k ++
        enc (enc (tk 1 (dp (k * val (Pp z) + (Bu z).length) (TBL delta k))) (enc (inc (Tb z)) (enc (Jb z) (Bu z)))) []))

theorem idx_tup (t j W b : Nat) (p : List Bool) : IsTupF 4 (idx L t j W b p) :=
  Found.Owf276.tup_enc 3 _ _ (Found.Owf276.tup_enc 2 _ _ (Found.Owf276.tup_enc 1 _ _
    (Found.Owf276.tup_enc 0 _ _ True.intro)))

theorem idx_vals (t j W b : Nat) (p : List Bool) :
    Tb (idx L t j W b p) = binB L t /\ Jb (idx L t j W b p) = binB L j /\ Wb (idx L t j W b p) = binB L W /\
    Bu (idx L t j W b p) = tr b /\ Pp (idx L t j W b p) = p := by
  refine And.intro (fE_enc _ _) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  · show fE (sE (idx L t j W b p)) = _
    unfold idx; rw [sE_enc, fE_enc]
  · show fE (sE (sE (idx L t j W b p))) = _
    unfold idx; rw [sE_enc, sE_enc, fE_enc]
  · show fE (sE (sE (sE (idx L t j W b p)))) = _
    unfold idx; rw [sE_enc, sE_enc, sE_enc, fE_enc]
  · show sE (sE (sE (sE (idx L t j W b p)))) = _
    unfold idx; rw [sE_enc, sE_enc, sE_enc, sE_enc]

end

theorem dp_len : forall (k : Nat) (l : List Bool), k <= l.length -> (dp k l).length + k = l.length
  | 0, l, _ => by rw [dp0]; rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: l, h => congrArg Nat.succ (dp_len k l (Nat.le_of_succ_le_succ h))

theorem dp_lens (k : Nat) (p : List Bool) (hp : p.length = k + (k + k)) :
    (dp k p).length = k + k /\ (dp k (dp k p)).length = k := by
  have h1 := dp_len k p (by rw [hp]; exact Nat.le_add_right _ _)
  rw [hp, Nat.add_comm k (k + k)] at h1
  have e1 : (dp k p).length = k + k :=
    Nat.le_antisymm (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq h1)) (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq h1.symm))
  have h2 := dp_len k (dp k p) (by rw [e1]; exact Nat.le_add_right _ _)
  rw [e1] at h2
  exact And.intro e1
    (Nat.le_antisymm (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq h2)) (Found.Owf117.cancel_r _ _ _ (Nat.le_of_eq h2.symm)))

theorem clF_val (delta : List Bool -> Nat -> Bool) (k L t j W b : Nat) (p : List Bool)
    (hj : j + 1 <= pow2 L) (hb : b < k) (hp : p.length = k + (k + k)) :
    clF delta k L (idx L t j W b p) = encCl L (scl delta k W t j b p) := by
  have ⟨vT, vJ, vW, vB, vP⟩ := idx_vals L t j W b p
  have ⟨l1, l2⟩ := dp_lens k p hp
  unfold clF TBL
  rw [vT, vJ, vW, vB, vP, leftB_val L W j hj, tr_len, look_val delta _ k p hp b hb,
    Found.Owf312.binB_succ L t, Found.Owf312.binB_succ L j]
  show _ = encCl L (wc (readV t (leftIdx W j) 0 k ++ (readV t j 0 k ++ readV t (j + 1) 0 k)) p
    [(delta p b, (t + 1, (j, b)))])
  have hA : (readV t (leftIdx W j) 0 k).length <= p.length := by
    rw [Found.Pnp9.length_readV, hp]; exact Nat.le_add_right _ _
  rw [wc_app _ _ _ p hA, Found.Pnp9.length_readV]
  have hB : (readV t j 0 k).length <= (dp k p).length := by
    rw [Found.Pnp9.length_readV, l1]; exact Nat.le_add_right _ _
  rw [wc_app _ _ _ (dp k p) hB, Found.Pnp9.length_readV]
  rw [block_enc L t (leftIdx W j) _ k 0 p (by rw [hp]; exact Nat.le_add_right _ _),
    block_enc L t j _ k 0 (dp k p) (by rw [l1]; exact Nat.le_add_right _ _),
    block_enc L t (j + 1) _ k 0 (dp k (dp k p)) (by rw [l2]; exact Nat.le_refl _)]
  show _ = _ ++ (_ ++ (_ ++ (litP L (delta p b, (t + 1, (j, b))) ++ [])))
  rw [Found.Owf125.app_nil']
  rfl

theorem cf_clF (delta : List Bool -> Nat -> Bool) (k L : Nat) : CompF (IdxP k L) (clF delta k L) := by
  have hT : forall z, IdxP k L z -> IsTupF 4 z := fun z h =>
    match h with
    | Exists.intro t (Exists.intro j (Exists.intro W (Exists.intro b (Exists.intro p hz)))) => by
      rw [hz.1]; exact idx_tup L t j W b p
  have cpk : forall i d, (i + 1) + d = 4 -> CompF (IdxP k L) (pk i) := fun i d hid =>
    cf_mono (IsTupF (i + 1)) (IdxP k L) (pk i) (cf_proj i) (fun z h => by
      have h4 := hT z h
      rw [<- hid] at h4
      exact Found.Owf227.tup_down d (i + 1) z h4)
  have cT : CompF (IdxP k L) Tb := cpk 0 3 rfl
  have cJ : CompF (IdxP k L) Jb := cpk 1 2 rfl
  have cW : CompF (IdxP k L) Wb := cpk 2 1 rfl
  have cB : CompF (IdxP k L) Bu := cpk 3 0 rfl
  have cP : CompF (IdxP k L) Pp := cf_mono (IsTupF 4) (IdxP k L) (sEk 4) (cf_sEk 4) hT
  have ck : CompF (IdxP k L) (fun _ => tr k) := trk _ k
  have cP1 : CompF (IdxP k L) (fun z => dp k (Pp z)) := cf_dp2 _ _ _ ck cP (fun _ => k) (fun _ _ => rfl)
  have cP2 : CompF (IdxP k L) (fun z => dp k (dp k (Pp z))) := cf_dp2 _ _ _ ck cP1 (fun _ => k) (fun _ _ => rfl)
  have cIJ : CompF (IdxP k L) (fun z => inc (Jb z)) :=
    cf_comp _ (fun _ => True) Jb inc cJ (cf_inc _) (fun _ _ => True.intro)
  have cIT : CompF (IdxP k L) (fun z => inc (Tb z)) :=
    cf_comp _ (fun _ => True) Tb inc cT (cf_inc _) (fun _ _ => True.intro)
  have mA := cf_mcat (IdxP k L) pcB (fun z => enc (Tb z) (enc (leftB L (Wb z) (Jb z)) [])) Pp (fun _ => k)
    (cf_cons2 _ _ _ cT (cf_cons2 _ _ _ (cf_leftB L _ Wb Jb cW cJ) (cf_nil _))) cP ck cf_pcB
  have mB := cf_mcat (IdxP k L) pcB (fun z => enc (Tb z) (enc (Jb z) [])) (fun z => dp k (Pp z)) (fun _ => k)
    (cf_cons2 _ _ _ cT (cf_cons2 _ _ _ cJ (cf_nil _))) cP1 ck cf_pcB
  have mC := cf_mcat (IdxP k L) pcB (fun z => enc (Tb z) (enc (inc (Jb z)) [])) (fun z => dp k (dp k (Pp z)))
    (fun _ => k) (cf_cons2 _ _ _ cT (cf_cons2 _ _ _ cIJ (cf_nil _))) cP2 ck cf_pcB
  have cBl : CompF (IdxP k L) (fun z => tr (Bu z).length) :=
    cf_comp _ (fun _ => True) Bu (fun y => tr y.length) cB (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cLk := cf_look delta (k + (k + k)) k (IdxP k L) Pp (fun z => (Bu z).length) cP cBl (fun z h =>
    match h with
    | Exists.intro t (Exists.intro j (Exists.intro W (Exists.intro b (Exists.intro p hz)))) => by
      rw [hz.1, (idx_vals L t j W b p).2.2.2.2]; exact hz.2.2.2)
  have cLit := cf_cons2 _ _ _ (cf_cons2 _ _ _ cLk (cf_cons2 _ _ _ cIT (cf_cons2 _ _ _ cJ cB))) (cf_nil (IdxP k L))
  exact cf_app2 _ _ _ mA (cf_app2 _ _ _ mB (cf_app2 _ _ _ mC cLit))

/-- Every window clause of the tableau is computed from a short index. -/
theorem succinct_windows (delta : List Bool -> Nat -> Bool) (k W T L : Nat) (hW : W <= pow2 L)
    (c : List (Bool × V)) (h : Mem c (windows delta k W T)) :
    Exists fun z : List Bool => IdxP k L z /\ clF delta k L z = encCl L c := by
  have ⟨t, j, b, p, _, hj, hb, hp, hc⟩ := windows_succ delta k W T c h
  have hpl : p.length = k + (k + k) := Found.Pnp8.allBits_len _ p hp
  have hj' : j + 1 <= pow2 L := Nat.le_trans hj hW
  refine Exists.intro (idx L t j W b p) (And.intro
    (Exists.intro t (Exists.intro j (Exists.intro W (Exists.intro b (Exists.intro p
      (And.intro rfl (And.intro hj' (And.intro hb hpl)))))))) ?_)
  rw [hc]
  exact clF_val delta k L t j W b p hj' hb hpl

end Found.Pnp273

#print axioms Found.Pnp273.idx_tup
#print axioms Found.Pnp273.idx_vals
#print axioms Found.Pnp273.dp_len
#print axioms Found.Pnp273.dp_lens
#print axioms Found.Pnp273.clF_val
#print axioms Found.Pnp273.cf_clF
#print axioms Found.Pnp273.succinct_windows
