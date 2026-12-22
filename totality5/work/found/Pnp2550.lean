/-
  T330 piece 2550. found/Pnp2550 -- chain 6-7, RedPP step 5i: every NP_RM language reduces to Sigma_3 in P/poly.
  For L in NP_RM with verifier V (in P_RM, so with circuits by Pnp757.p_rm_ppoly) and witness bound B = pe b n, at
  each input length n the circuits C_l of V at lengths mOf n l (l <= B) are collected (circs), turned into pattern
  templates (mkTs, Pnp2533), combined by the OR template (Pnp2547) at tag t = 4(B + 1) and encoded at width
  W = t + 3 + M (M bounds all indices, Pnp2545). For |x| = n: L x = sg (fill x T_n) (tmpl_n): sg of the encoding is
  satisfiability (sg_sat), the OR is satisfiable iff some block is (Pnp2541.or_sat), block l is satisfiable iff a
  witness of length l is accepted (Pnp2539.wl_sat). The template length is at most Phi(n), a polynomial in n,
  pe b n and pe e (2n + 2 + pe b n) (Pnp2549), given by a PE (pe_PhiP). Substituting T_n into circuits for sg
  (Pnp2543) gives circuits for L: np_red. In particular RedPP holds (redPP), so forms (iii) and (iv) of H67 meet
  (Pnp2525.iv_iii without hypothesis).
    * CP, nthC, circs, mkTs, len_mkTs, nth_fill, len_le_size, sg_sat, Kf, Mf, Wf, Phi, KP, PhiP, pe_PhiP, sumW_mk,
      bd_mono, tmpl_n, np_red, redPP, iv_iii', o0_of_sig3_iv.
  CIC dependence: none.
-/
import found.Pnp2549
import found.Pnp2543
import found.Pnp757
import lib.Semi
namespace Found.Pnp2550
set_option autoImplicit false
open LibAccCoEdCnf (Lit cnfT)
open LibAccMcsp (mapB)
open LibAccBinCnf (TLit fill cst tCnfB len_cst)
open LibAccSig3Bin (shiftF encSig3 hdr WF shT len_hdr)
open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp191 (asg)
open Found.Pnp314 (gatesV)
open Found.Pnp679 (Circ sizeC rdW evalC accC InPpoly)
open Found.Pnp2529 (CnfP cnfP_mono)
open Found.Pnp2533 (tmplK fill_tmpl)
open Found.Pnp2535 (nC nO)
open Found.Pnp2537 (patL encF)
open Found.Pnp2539 (mOf wl wl_sat)
open Found.Pnp2541 (orF nthF or_sat)
open Found.Pnp2545 (BdV wl_bd size_nC)
open Found.Pnp2547 (orT FL wf_or encOr_fill len_mapB)
open Found.Pnp2549 (cw cw_map len_tcnf cw_tmplK sumW cw_orT len_encF lt_pow2)

/-- The circuit c computes V at length mOf n l within size pe e (mOf n l). -/
def CP (V : List Bool -> Bool) (e : PE) (n l : Nat) (c : Prod Circ Nat) : Prop :=
  sizeC c.1 <= pe e (mOf n l) /\ forall z : List Bool, z.length = mOf n l -> rdW (evalC (asg z) c.1) c.2 = V z

def nthC : List (Prod Circ Nat) -> Nat -> Prod Circ Nat
  | [], _ => ([], 0)
  | c :: _, 0 => c
  | _ :: Cs, p + 1 => nthC Cs p

theorem circs (V : List Bool -> Bool) (e : PE)
    (hC : forall m, Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= pe e m /\ forall z : List Bool, z.length = m -> rdW (evalC (asg z) C) o = V z) (n : Nat) :
    forall k j : Nat, Exists fun Cs : List (Prod Circ Nat) => Cs.length = k /\
      forall i, i < k -> CP V e n (j + i) (nthC Cs i)
  | 0, _ => ⟨[], rfl, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | k + 1, j => by
    have ⟨C, o, hs, hv⟩ := hC (mOf n j)
    have ⟨Cs, hl, hp⟩ := circs V e hC n k (j + 1)
    refine ⟨(C, o) :: Cs, congrArg Nat.succ hl, fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨hs, hv⟩
    | succ i =>
      have q := hp i (Nat.lt_of_succ_lt_succ hi)
      rw [show j + 1 + i = j + (i + 1) by lib_nat] at q
      exact q

def mkTs (n : Nat) : Nat -> List (Prod Circ Nat) -> List (List (List TLit))
  | _, [] => []
  | j, c :: Cs => tmplK (nC (mOf n j) c.1) (nO c.1 c.2) (patL (encF n)) (mOf n j) :: mkTs n (j + 1) Cs

theorem len_mkTs (n : Nat) : forall (j : Nat) (Cs : List (Prod Circ Nat)), (mkTs n j Cs).length = Cs.length
  | _, [] => rfl
  | j, _ :: Cs => congrArg Nat.succ (len_mkTs n (j + 1) Cs)

theorem nth_fill (n : Nat) (xs : List Bool) : forall (Cs : List (Prod Circ Nat)) (j p : Nat), p < Cs.length ->
    nthF (mapB (FL (asg xs)) (mkTs n j Cs)) p = wl (nthC Cs p).1 (nthC Cs p).2 n (j + p) xs
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | c :: _, j, 0, _ => fill_tmpl (asg xs) (nC (mOf n j) c.1) (nO c.1 c.2) (patL (encF n)) (mOf n j)
  | _ :: Cs, j, p + 1, h => by
    have q := nth_fill n xs Cs (j + 1) p (Nat.lt_of_succ_lt_succ h)
    rw [show j + 1 + p = j + (p + 1) by lib_nat] at q
    exact q

theorem len_le_size : forall C : Circ, C.length <= sizeC C
  | [] => Nat.le_refl 0
  | g :: C => by
    show C.length + 1 <= gatesV g + 1 + sizeC C
    rw [show gatesV g + 1 + sizeC C = sizeC C + 1 + gatesV g by lib_nat]
    exact Nat.le_trans (Nat.succ_le_succ (len_le_size C)) (Nat.le_add_right _ _)

/-- sg of a well-formed shifted encoding is satisfiability. -/
theorem sg_sat (W : Nat) (f : List (List Lit)) (hw : WF W (shiftF f)) :
    Found.Pnp2525.sg (encSig3 W (shiftF f)) = true <-> Exists fun a : Prod Nat Nat -> Bool => cnfT a f = true := by
  refine (Found.Pnp2456.bridge _).trans ?_
  constructor
  · intro ⟨W', f', hw', e, ht⟩
    have q := LibAccSig3Bin.enc_inj W W' _ f' hw hw' e
    rw [← q.2] at ht
    exact (LibAccSig3Bin.sat_sig3 _).1 ht
  · intro hs
    exact ⟨W, _, hw, rfl, (LibAccSig3Bin.sat_sig3 _).2 hs⟩

def Kf (S m : Nat) : Nat := 16 * (S + 1) + 4 + 2 * m
def Mf (S m : Nat) : Nat := m + (S + (S + 2))
def Wf (B S m : Nat) : Nat := 4 * (B + 1) + 3 + Mf S m
/-- The template length bound. -/
def Phi (B S m : Nat) : Nat :=
  (Wf B S m + 1) + (1 + (2 + 2 * Wf B S m) * ((B + 1) + 1 + 2 * ((B + 1) * Kf S m)))

def KP (S m : PE) : PE := .add (.add (.mul (.c 16) (.add S (.c 1))) (.c 4)) (.mul (.c 2) m)
def MP (S m : PE) : PE := .add m (.add S (.add S (.c 2)))
def WP (B S m : PE) : PE := .add (.add (.mul (.c 4) (.add B (.c 1))) (.c 3)) (MP S m)
def PhiP (B S m : PE) : PE :=
  .add (.add (WP B S m) (.c 1)) (.add (.c 1) (.mul (.add (.c 2) (.mul (.c 2) (WP B S m)))
    (.add (.add (.add B (.c 1)) (.c 1)) (.mul (.c 2) (.mul (.add B (.c 1)) (KP S m))))))

theorem pe_PhiP (B S m : PE) (n : Nat) : pe (PhiP B S m) n = Phi (pe B n) (pe S n) (pe m n) := rfl

theorem sumW_mk (V : List Bool -> Bool) (e : PE) (n B : Nat) : forall (Cs : List (Prod Circ Nat)) (j : Nat),
    (forall i, i < Cs.length -> CP V e n (j + i) (nthC Cs i)) -> j + Cs.length <= B + 1 ->
    sumW (mkTs n j Cs) <= Cs.length * Kf (pe e (mOf n B)) (mOf n B)
  | [], _, _, _ => Nat.zero_le _
  | c :: Cs, j, hp, hj => by
    show Found.Pnp2549.cw (tmplK (nC (mOf n j) c.1) (nO c.1 c.2) (patL (encF n)) (mOf n j)) + sumW (mkTs n (j + 1) Cs) <=
      (Cs.length + 1) * Kf (pe e (mOf n B)) (mOf n B)
    have hjB : j <= B := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le Cs.length)) j)) hj)
    have hm : mOf n j <= mOf n B := Nat.add_le_add_left hjB _
    have h0 := (hp 0 (Nat.zero_lt_succ _)).1
    have hs : sizeC c.1 <= pe e (mOf n B) := Nat.le_trans h0 (pe_mono _ _ hm e)
    have h1 : Found.Pnp2549.cw (tmplK (nC (mOf n j) c.1) (nO c.1 c.2) (patL (encF n)) (mOf n j)) <=
        Kf (pe e (mOf n B)) (mOf n B) := by
      refine Nat.le_trans (cw_tmplK _ _ _ _) ?_
      rw [size_nC]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 16 (Nat.add_le_add_right hs 1)) 4)
        (Nat.mul_le_mul_left 2 hm)
    have h2 := sumW_mk V e n B Cs (j + 1) (fun i hi => by
        have q := hp (i + 1) (Nat.succ_lt_succ hi)
        rw [show j + (i + 1) = j + 1 + i by lib_nat] at q
        exact q) (by rw [show j + 1 + Cs.length = j + (Cs.length + 1) by lib_nat]; exact hj)
    rw [show (Cs.length + 1) * Kf (pe e (mOf n B)) (mOf n B) =
      Kf (pe e (mOf n B)) (mOf n B) + Cs.length * Kf (pe e (mOf n B)) (mOf n B) by lib_nat]
    exact Nat.add_le_add h1 h2

theorem bd_mono (M M' : Nat) (h : M <= M') (f : List (List Lit)) (hf : CnfP (BdV M) f) : CnfP (BdV M') f :=
  cnfP_mono (fun v (hv : BdV M v) => (⟨hv.1, Nat.lt_of_lt_of_le hv.2 h⟩ : BdV M' v)) f hf

/-- **At each length n, L is sg of a template filled with x, of length at most Phi.** -/
theorem tmpl_n (L V : List Bool -> Bool) (e b : PE)
    (hC : forall m, Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= pe e m /\ forall z : List Bool, z.length = m -> rdW (evalC (asg z) C) o = V z)
    (hiff : forall x, L x = true <-> Exists fun w : List Bool => w.length <= pe b x.length /\ V (Found.Pnp4.enc x w) = true)
    (n : Nat) : Exists fun T : List (Sum Bool Nat) =>
      T.length <= Phi (pe b n) (pe e (mOf n (pe b n))) (mOf n (pe b n)) /\
      forall x : List Bool, x.length = n -> L x = Found.Pnp2525.sg (fill (asg x) T) := by
  generalize hB : pe b n = B
  have ⟨Cs, hl, hp⟩ := circs V e hC n (B + 1) 0
  generalize hS : pe e (mOf n B) = S
  generalize hm : mOf n B = m
  have hBm : B + 1 <= m := by
    rw [← hm, show mOf n B = (encF n).length + B from rfl, len_encF]
    rw [show 2 * n + 2 + B = (B + 1) + (2 * n + 1) by lib_nat]; exact Nat.le_add_right _ _
  refine ⟨cst (hdr (Wf B S m)) ++ tCnfB (Wf B S m) (mapB (mapB shT) (orT (4 * (B + 1)) (mkTs n 0 Cs))), ?_, ?_⟩
  · -- length
    rw [Found.Pnp650.len_app, len_cst, len_hdr]
    refine Nat.add_le_add_left (Nat.le_trans (len_tcnf _ _) (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) 1)) _
    rw [cw_map]
    refine Nat.le_trans (cw_orT _ _) ?_
    rw [len_mkTs, hl]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 ?_) _
    have q := sumW_mk V e n B Cs 0 (fun i hi => hp i (by rw [← hl]; exact hi)) (by rw [Nat.zero_add, hl]; exact Nat.le_refl _)
    rw [hl, hS, hm] at q
    exact q
  · intro x hx
    have hlF : (mapB (FL (asg x)) (mkTs n 0 Cs)).length = B + 1 := by rw [len_mapB, len_mkTs, hl]
    have hblk : forall p, p < (mapB (FL (asg x)) (mkTs n 0 Cs)).length ->
        CnfP (BdV (Mf S m)) (nthF (mapB (FL (asg x)) (mkTs n 0 Cs)) p) := by
      intro p hp'
      rw [hlF] at hp'
      have hpc : p < Cs.length := by rw [hl]; exact hp'
      rw [nth_fill n x Cs 0 p hpc, Nat.zero_add]
      have hcp := hp p (by rw [hl] at hpc; exact hpc)
      rw [Nat.zero_add] at hcp
      have hmp : mOf n p <= m := by rw [← hm]; exact Nat.add_le_add_left (Nat.le_of_lt_succ hp') _
      have hsz : sizeC (nthC Cs p).1 <= S := by
        rw [← hS]; exact Nat.le_trans hcp.1 (pe_mono _ _ (Nat.add_le_add_left (Nat.le_of_lt_succ hp') _) e)
      refine bd_mono _ _ ?_ _ (wl_bd _ _ n p x)
      exact Nat.add_le_add hmp (Nat.add_le_add hsz (Nat.add_le_add_right (Nat.le_trans (len_le_size _) hsz) 2))
    have hwf : WF (Wf B S m) (shiftF (orF (4 * (B + 1)) (mapB (FL (asg x)) (mkTs n 0 Cs)))) := by
      refine wf_or _ (Mf S m) _ _ hblk (by rw [hlF]; exact Nat.le_refl _) (by rw [hlF]; exact Nat.le_trans hBm (Nat.le_add_right _ _)) ?_ ?_
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ (Mf S m)) (lt_pow2 _))
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left (Mf S m) _) (lt_pow2 _))
    rw [← encOr_fill]
    refine Found.Pnp2452.bool_eq _ _ ((hiff x).trans ?_)
    refine Iff.trans ?_ (sg_sat _ _ hwf).symm
    refine Iff.trans ?_ (or_sat _ _ (fun p hp' => cnfP_mono (fun v (hv : BdV (Mf S m) v) => hv.1) _ (hblk p hp'))
      (by rw [hlF]; exact Nat.le_refl _)).symm
    rw [hx, hB, hlF]
    constructor
    · intro ⟨w, hw, hv⟩
      have hpc : w.length < Cs.length := by rw [hl]; exact Nat.lt_succ_of_le hw
      have hcp := hp w.length (by rw [← hl]; exact hpc)
      rw [Nat.zero_add] at hcp
      refine ⟨w.length, Nat.lt_succ_of_le hw, ?_⟩
      rw [nth_fill n x Cs 0 _ hpc, Nat.zero_add]
      exact (wl_sat V _ _ n _ hcp.2 x hx).2 ⟨w, rfl, hv⟩
    · intro ⟨p, hp', a, ha⟩
      have hpc : p < Cs.length := by rw [hl]; exact hp'
      have hcp := hp p (by rw [← hl]; exact hpc)
      rw [Nat.zero_add] at hcp
      rw [nth_fill n x Cs 0 p hpc, Nat.zero_add] at ha
      have ⟨w, hw, hv⟩ := (wl_sat V _ _ n p hcp.2 x hx).1 ⟨a, ha⟩
      exact ⟨w, by rw [hw]; exact Nat.le_of_lt_succ hp', hv⟩

/-- **Every NP_RM language has polynomial circuits if Sig3Lang does.** -/
theorem np_red (L : List Bool -> Bool) (hL : Found.Owf4.InNPrm L) (hs : InPpoly Found.Pnp2525.sg) : InPpoly L := by
  have ⟨V, b, hV, hiff⟩ := hL
  have ⟨e, hC⟩ := Found.Pnp757.p_rm_ppoly V hV
  have ⟨es, hS⟩ := hs
  let mP : PE := .add (.add (.mul (.c 2) .x) (.c 2)) b
  refine ⟨comp es (PhiP b (comp e mP) mP), fun n => ?_⟩
  have ⟨T, hT, hTv⟩ := tmpl_n L V e b hC hiff n
  have ⟨C, o, hsz, hv⟩ := hS T.length
  refine ⟨C.map (Found.Pnp2543.subT T), o, ?_, ?_⟩
  · rw [Found.Pnp2543.size_subT, pe_comp, pe_PhiP, pe_comp]
    have em : mOf n (pe b n) = pe mP n := by
      show (encF n).length + pe b n = 2 * n + 2 + pe b n
      rw [len_encF]
    rw [em] at hT
    exact Nat.le_trans hsz (pe_mono _ _ hT es)
  · intro x hx
    show rdW (accC (asg x) [] (C.map (Found.Pnp2543.subT T))) o = L x
    rw [Found.Pnp2543.acc_subT, hTv x hx]
    exact hv _ (Found.Pnp2543.len_fill _ _)

/-- **RedPP holds.** -/
theorem redPP : Found.Pnp2525.RedPP := np_red Found.Pnp2509.LA Found.Pnp2509.np_LA

/-- Form (iv) of H67 implies form (iii), with no hypothesis left. -/
theorem iv_iii' (h : Found.Pnp2509.H67iv) : Found.Pnp2507.H67iii := Found.Pnp2525.iv_iii redPP h

/-- **Sig3Lang outside InAccD and the single-language form (iv) of H67 give O0.** -/
theorem o0_of_sig3_iv (L : List Bool -> Bool) (hL : forall y, L y = true <-> LibAccSig3Bin.Sig3Lang y)
    (hn : Not (Found.Pnp2329.InAccD L)) (h : Found.Pnp2509.H67iv) : Found.Pnp2329.O0 :=
  Found.Pnp2522.o0_of_sig3_iii L hL hn (iv_iii' h)

end Found.Pnp2550

#print axioms Found.Pnp2550.circs
#print axioms Found.Pnp2550.len_mkTs
#print axioms Found.Pnp2550.nth_fill
#print axioms Found.Pnp2550.len_le_size
#print axioms Found.Pnp2550.sg_sat
#print axioms Found.Pnp2550.pe_PhiP
#print axioms Found.Pnp2550.sumW_mk
#print axioms Found.Pnp2550.bd_mono
#print axioms Found.Pnp2550.tmpl_n
#print axioms Found.Pnp2550.np_red
#print axioms Found.Pnp2550.redPP
#print axioms Found.Pnp2550.iv_iii'
#print axioms Found.Pnp2550.o0_of_sig3_iv
