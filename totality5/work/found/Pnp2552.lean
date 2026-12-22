/-
  T330 piece 2552. found/Pnp2552 -- chain 6-7, RedAA: every NP_RM language reduces to Sigma_3 inside ACC0.
  The template T_n of Pnp2550 reads only input bits below n (Pnp2551), so tmpl_nA gives, at each length n, a template
  of polynomial length with L x = sg (fill x T_n) and all input reads below n. Given an ACC0 formula f for sg at
  length |T_n| (InAccD: code length, depth, moduli), substituting for each input variable i the formula of the i-th
  template entry (a constant gate or the variable x_j, LibAccSatLb.tbit) gives a formula for L at length n
  (asg_fillT, LibAccCompose.ev_sub): depth at most one more, the same moduli, and code length at most (n + 2) times
  as long (Pnp2454.len_subK, len_tb). So InAccD sg gives InAccD L for every L in NP_RM (np_redA), RedAA holds (redAA),
  and with RedPP (Pnp2550) the single-language forms (iii) and (iv) of H67 meet both ways.
    * tmpl_nA, len_tb, asg_fillT, np_redA, redAA, s7_of_iii.
  CIC dependence: none.
-/
import found.Pnp2551
import found.Pnp2454
import found.Pnp2464
import lib.Semi
namespace Found.Pnp2552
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

open Found.Pnp2550 (CP nthC circs mkTs len_mkTs nth_fill len_le_size sg_sat Kf Mf Wf Phi PhiP pe_PhiP sumW_mk bd_mono)
open Found.Pnp2551 (AllS IB all_Tn getT_IB)
open Found.Pnp815 (AF evA dpA)
open Found.Pnp821 (encA)
open LibAccCompose (substA)

theorem tmpl_nA (L V : List Bool -> Bool) (e b : PE)
    (hC : forall m, Exists fun C : Circ => Exists fun o : Nat =>
      sizeC C <= pe e m /\ forall z : List Bool, z.length = m -> rdW (evalC (asg z) C) o = V z)
    (hiff : forall x, L x = true <-> Exists fun w : List Bool => w.length <= pe b x.length /\ V (Found.Pnp4.enc x w) = true)
    (n : Nat) : Exists fun T : List (Sum Bool Nat) =>
      T.length <= Phi (pe b n) (pe e (mOf n (pe b n))) (mOf n (pe b n)) /\ AllS n T /\
      forall x : List Bool, x.length = n -> L x = Found.Pnp2525.sg (fill (asg x) T) := by
  generalize hB : pe b n = B
  have ⟨Cs, hl, hp⟩ := circs V e hC n (B + 1) 0
  generalize hS : pe e (mOf n B) = S
  generalize hm : mOf n B = m
  have hBm : B + 1 <= m := by
    rw [← hm, show mOf n B = (encF n).length + B from rfl, len_encF]
    rw [show 2 * n + 2 + B = (B + 1) + (2 * n + 1) by lib_nat]; exact Nat.le_add_right _ _
  refine ⟨cst (hdr (Wf B S m)) ++ tCnfB (Wf B S m) (mapB (mapB shT) (orT (4 * (B + 1)) (mkTs n 0 Cs))), ?_, all_Tn n _ _ 0 Cs, ?_⟩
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

theorem len_tb (n i : Nat) (s : Sum Bool Nat) (h : IB n s) :
    (encA (LibAccSatLb.tbit s) []).length <= i + n + 4 := by
  cases s with
  | inl b => cases b with
    | true => exact Nat.le_add_left 4 (i + n)
    | false => exact Nat.le_add_left 4 (i + n)
  | inr j =>
    show (Found.Pnp760.unA j []).length + 1 + 1 <= i + n + 4
    rw [Found.Pnp2321.len_unA_eq]
    show 0 + j + 1 + 1 + 1 <= i + n + 4
    have hj : j < n := h
    rw [Nat.zero_add, show i + n + 4 = (n + 3) + (i + 1) by lib_nat]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt hj) 3) (Nat.le_add_right _ _)

theorem asg_fillT (x : Nat -> Bool) : forall (t : List (Sum Bool Nat)) (i : Nat),
    asg (fill x t) i = evA x (LibAccSatLb.tbit (LibAccSatLb.getT t i))
  | [], i => by cases i <;> rfl
  | s :: _, 0 => by
    show LibAccBinCnf.fillB x s = _
    rw [LibAccSatLb.ev_tbit]; rfl
  | _ :: t, i + 1 => asg_fillT x t i

/-- **Every NP_RM language is in InAccD if Sig3Lang is.** -/
theorem np_redA (L : List Bool -> Bool) (hL : Found.Owf4.InNPrm L) (hs : Found.Pnp2329.InAccD Found.Pnp2525.sg) :
    Found.Pnp2329.InAccD L := by
  have ⟨V, b, hV, hiff⟩ := hL
  have ⟨e, hC⟩ := Found.Pnp757.p_rm_ppoly V hV
  have ⟨es, d, M, hS⟩ := hs
  let mP : PE := .add (.add (.mul (.c 2) .x) (.c 2)) b
  refine ⟨.mul (.add .x (.c 2)) (comp es (PhiP b (comp e mP) mP)), d + 1, M, fun n => ?_⟩
  have ⟨T, hT, hA, hTv⟩ := tmpl_nA L V e b hC hiff n
  have ⟨f, hl, hd, hm, hv⟩ := hS T.length
  refine ⟨substA (fun i => LibAccSatLb.tbit (LibAccSatLb.getT T i)) f, ?_, ?_, ?_, ?_⟩
  · have hs' := Found.Pnp2454.len_subK _ n (fun i => len_tb n i _ (getT_IB n T i hA)) f
    have em : mOf n (pe b n) = pe mP n := by
      show (encF n).length + pe b n = 2 * n + 2 + pe b n
      rw [Found.Pnp2549.len_encF]
    rw [em] at hT
    have hp : pe (.mul (.add .x (.c 2)) (comp es (PhiP b (comp e mP) mP))) n =
        (n + 2) * pe es (Phi (pe b n) (pe e (pe mP n)) (pe mP n)) := by
      show (n + 2) * pe (comp es (PhiP b (comp e mP) mP)) n = _
      rw [pe_comp, pe_PhiP, pe_comp]
    rw [hp]
    exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans hs' (Nat.mul_le_mul_left _ (Nat.le_trans hl (pe_mono _ _ hT es))))
  · exact Nat.le_trans (LibAccCompose.dp_sub _ 1 (fun _ => Found.Pnp2464.dp_tbit _) f) (Nat.add_le_add_right hd 1)
  · exact Found.Pnp2298.modLe_of M _ (LibAccCompose.mod_sub _ M (fun _ => Found.Pnp2464.mod_tbit M _) f
      (Found.Pnp2298.modLe_to M f hm))
  · intro x hx
    rw [LibAccCompose.ev_sub]
    have hc : evA (fun i => evA (asg x) (LibAccSatLb.tbit (LibAccSatLb.getT T i))) f = evA (asg (fill (asg x) T)) f :=
      LibAccCompose.ev_congr _ _ (fun i => (asg_fillT (asg x) T i).symm) f
    rw [hc, hv _ (Found.Pnp2543.len_fill _ _), hTv x hx]

/-- **RedAA holds.** -/
theorem redAA : Found.Pnp2525.RedAA := np_redA Found.Pnp2509.LA Found.Pnp2509.np_LA

/-- Form (iii) of H67 gives S7 from LA outside InAccD, with no hypothesis left. -/
theorem s7_of_iii (h : Found.Pnp2507.H67iii) (hla : Not (Found.Pnp2329.InAccD Found.Pnp2509.LA)) : Found.Pnp2329.S7 :=
  Found.Pnp2525.iii_s7 redAA h hla

end Found.Pnp2552

#print axioms Found.Pnp2552.tmpl_nA
#print axioms Found.Pnp2552.len_tb
#print axioms Found.Pnp2552.asg_fillT
#print axioms Found.Pnp2552.np_redA
#print axioms Found.Pnp2552.redAA
#print axioms Found.Pnp2552.s7_of_iii
