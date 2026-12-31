/-
  T330 piece 3633. found/Pnp3633 -- H67 route (i), step 8f-8m (path P6, wrapping): the promise magnification step.
  Under NPinP (a theorem hypothesis only) the one budget-free seedless decider (Pnp3627 programs, Pnp3632 run_all) at
  the parameters of Pnp3618 with a = k + 1 is a promise decider for yesG (k + 1) against NEx (2a + 7): on every truth
  table of n + 1 >= 1 variables it stops within |T| (lg|T| + 1)^(2c) steps (Pnp3631 budgets and time_poly), stays
  inside, outputs true on yes instances (Pnp3625 yes_good with Sn3567.out_yes) and false on no instances (Pnp3621,
  Pnp3622 with Sn3567.out_no and the parameter facts of Pnp3615) (magP_of_dec). With Pnp3623 this gives
  MagP k (2(k+1)+7), and P != NP follows from LBgapP k (o0_of_dec).
    * rep_len, zs_len, lgS, sq3, parts7, magP_of_dec, o0_of_dec.
  CIC dependence: none.
-/
import found.Pnp3632
import found.Pnp3631
import found.Pnp3625
import found.Pnp3623
import found.Pnp3622
import found.Pnp3615
import found.Pnp3469
import found.Pnp2302
namespace Found.Pnp3633
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp3352 (CompRMD)
open Found.Owf127 (maxR)
open Found.Pnp3618 (pS pL pl pM pc)
open Found.Pnp3630 (sE le_add_r le_add_l)
open Found.Pnp3631 (yE)

theorem rep_len (b : Bool) : forall m : Nat, (List.replicate m b).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (rep_len b m)

theorem zs_len : forall m : Nat, (Found.Pnp625.zs m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (zs_len m)

theorem lgS (m : Nat) (f : List Bool -> Bool) :
    Found.Pnp2290.lgF (Found.Sn3455.srcF m f).length (Found.Sn3455.srcF m f).length = m := Found.Pnp3517.lg_src m f

theorem sq3 (n c : Nat) : (n + 1 + 2) ^ c <= (n + 1 + 1) ^ (2 * c) := by
  have h : n + 1 + 2 <= (n + 1 + 1) * (n + 1 + 1) := by
    have e : (n + 1 + 1) * (n + 1 + 1) = n + 1 + 2 + (n * n + 3 * n + 1) := by lib_nat
    rw [e]
    exact Nat.le_add_right _ _
  have e2 : (n + 1 + 1) ^ (2 * c) = ((n + 1 + 1) * (n + 1 + 1)) ^ c := by
    rw [Found.Owf12.pow_mul' (n + 1 + 1) 2 c]
    have e3 : (n + 1 + 1) ^ 2 = (n + 1 + 1) * (n + 1 + 1) := by
      show 1 * (n + 1 + 1) * (n + 1 + 1) = _
      rw [Nat.one_mul]
    rw [e3]
  rw [e2]
  exact Found.Pnp2670.pow_mono _ _ h c

theorem parts7 (A B C D E F G : Nat) :
    A <= A + B + C + D + E + F + G /\ B <= A + B + C + D + E + F + G /\ C <= A + B + C + D + E + F + G /\
    D <= A + B + C + D + E + F + G /\ E <= A + B + C + D + E + F + G /\ F <= A + B + C + D + E + F + G /\
    G <= A + B + C + D + E + F + G :=
  ⟨le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (Nat.le_refl _)))))),
   le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _)))))),
   le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _))))),
   le_add_r _ _ _ (le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _)))),
   le_add_r _ _ _ (le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _))),
   le_add_r _ _ _ (le_add_l _ _ _ (Nat.le_refl _)),
   le_add_l _ _ _ (Nat.le_refl _)⟩

/-- the register constant of the seven component programs. -/
def Rof (F F2 FK FV FP FF FO : List Ins) : Nat :=
  maxR F + 17 + (maxR F2 + 17) + (maxR FK + 17) + (maxR FV + 17) + (maxR FP + 17) + (maxR FF + 17) + (maxR FO + 17)

/-- **the promise magnification step: the seedless decider decides the gap problem near-linearly under NPinP.** -/
theorem magP_of_dec (k : Nat) : Found.Pnp3623.MagP k (2 * (k + 1) + 7) := fun hp =>
  match Found.Pnp3627.progs (k + 1) hp with
  | ⟨FK, eK, FV, eV, F, e, F2, e2, FP, eP, FF, eF, FO, eO, ⟨clK, clV, cl1, cl2, clP, clF, clO⟩, cK, cV, c1, c2, cP, cFO⟩ =>
    match Found.Pnp3631.time_poly (k + 1) eK eV e e2 eP eF eO (Rof F F2 FK FV FP FF FO) with
    | ⟨c, hc⟩ => ⟨2 * c, Found.Sn3553.decProgH 0 0 0 0 0 0 0 FK FV F F2 FP FF FO, fun x hx => by
      have h2 := hx.2
      have hlen := hx.1
      revert hlen
      cases hm : Found.Pnp2507.lg x.length with
      | zero =>
        intro hlen
        rw [hlen] at h2
        exact absurd h2 (Nat.lt_irrefl 1)
      | succ n =>
        intro hlen
        obtain ⟨f, hf⟩ := Found.Pnp3469.tab_fun (n + 1) x hlen
        subst hf
        have hd : (Found.Pnp625.zs (n + 1)).length = n + 1 := zs_len (n + 1)
        obtain ⟨hS1, hSn, hSn1, hSL, hSl, hSI, hSp⟩ := Found.Pnp3630.s_ok (k + 1) n (fun _ => [])
        obtain ⟨hY168, hYN, hYlg, hYR, hYK, hYV, hYt⟩ := Found.Pnp3631.y_ok (k + 1) n eK eV e e2 eP eF eO (Rof F F2 FK FV FP FF FO)
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := parts7 (maxR F + 17) (maxR F2 + 17) (maxR FK + 17) (maxR FV + 17)
          (maxR FP + 17) (maxR FF + 17) (maxR FO + 17)
        have hk : (Found.Pnp625.zs (n + 1)).length <= pe (sE (k + 1)) (n + 1) := by rw [hd]; exact hSn1
        have hNS : pe (pL (k + 1)) (n + 1) * pe (pl (k + 1)) (n + 1) <= pe (sE (k + 1)) (n + 1) :=
          Nat.le_trans (Nat.le_add_left _ 0) hSp
        have hLS := Found.Sn3524.len_loop_sq n (pe (pL (k + 1)) (n + 1)) (pe (pl (k + 1)) (n + 1)) (pe (pM (k + 1)) (n + 1)) 0
          (fun _ => []) f (Found.Pnp625.zs (n + 1)).length (Found.Pnp2673.pairsOf f []) (fun p h => by cases h)
          (pe (pL (k + 1)) (n + 1) * pe (pl (k + 1)) (n + 1)) (pe (sE (k + 1)) (n + 1)) hS1 hSn hSL hSl (Nat.zero_le _) hk hSI hSp
        have hbS := Found.Sn3572.bS_le n (pe (pL (k + 1)) (n + 1)) (pe (pl (k + 1)) (n + 1)) (pe (pM (k + 1)) (n + 1))
          (pe (pc (k + 1)) (n + 1)) 0 (fun _ => []) f (Found.Pnp625.zs (n + 1))
          (pe (pL (k + 1)) (n + 1) * pe (pl (k + 1)) (n + 1)) (pe (sE (k + 1)) (n + 1)) hd hS1 hSn hSL hNS
        have h126 := Nat.le_trans hbS (Nat.mul_le_mul_right (pe (sE (k + 1)) (n + 1) * pe (sE (k + 1)) (n + 1))
          (Nat.le_add_right 126 42))
        have hrun := Found.Pnp3632.run_all n (pe (pL (k + 1)) (n + 1)) (pe (pl (k + 1)) (n + 1)) (pe (pM (k + 1)) (n + 1))
          (pe (pc (k + 1)) (n + 1)) 0 (fun _ => []) f (Found.Pnp625.zs (n + 1)) hd (fun _ _ _ hz => by cases hz)
          F e c1 F2 e2 c2 Found.Pnp3620.PU FK eK (Found.Pnp3620.hKz (k + 1)) cK Found.Pnp3620.PU FV eV (Found.Pnp3620.hVz (k + 1)) cV
          FP eP cP FF eF (by rw [hd]; exact (cFO (n + 1)).1) FO eO (by rw [hd]; exact (cFO (n + 1)).2)
          clK clV cl1 cl2 clP clF clO
          (pe (pL (k + 1)) (n + 1) * pe (pl (k + 1)) (n + 1)) (pe (sE (k + 1)) (n + 1))
          ⟨_, rfl⟩ ⟨_, rfl⟩
          (by rw [lgS, hd]; exact Found.Pnp3620.hKz_val (k + 1) (n + 1))
          (by rw [lgS, hd]; exact (Found.Pnp3620.hVz_val (k + 1) n (fun _ => [])).trans
                (Found.Pnp3627.v0F_eq n _ _ _ 0 (fun _ => []) (n + 1) []).symm)
          hS1 hSn hSL hSl (Nat.zero_le _) hk hSI hSp
          (Found.Sn3455.srcF (Found.Pnp625.zs (n + 1)).length f).length (pe (yE (k + 1) eK eV e e2 eP eF eO (Rof F F2 FK FV FP FF FO)) (n + 1))
          (Nat.le_refl _) (by rw [lgS, hd]; exact Nat.le_trans (Nat.le_succ _) hYlg) hY168 hYN
          (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hYlg)
          (by rw [lgS, hd]; show pe eK ((List.replicate (n + 1) true).length + 1) <= _; rw [rep_len]; exact hYK)
          (by rw [lgS, hd]; show pe eV ((List.replicate (n + 1) true).length + 1) <= _; rw [rep_len]; exact hYV)
          (hYt _ hLS.1).1 (hYt _ hLS.1).2.1 (hYt _ (Nat.le_refl _)).2.2.1 (Nat.le_trans h126 hY168)
          (hYt _ h126).2.2.2.1 (hYt _ h126).2.2.2.2
          (Nat.le_trans r1 hYR) (Nat.le_trans r2 hYR) (Nat.le_trans r3 hYR) (Nat.le_trans r4 hYR)
          (Nat.le_trans r5 hYR) (Nat.le_trans r6 hYR) (Nat.le_trans r7 hYR)
        obtain ⟨NN, y, hN, hR, hI, hy⟩ := hrun
        have hsrc : Found.Sn3455.srcF (Found.Pnp625.zs (n + 1)).length f = Found.Sn3455.srcF (n + 1) f := by rw [hd]
        rw [hsrc] at hN hR hI
        have hL0 : (2 * (n + 1) ^ (k + 1) + 1) * (n + 1 + (n + 1) ^ (k + 1)) <= pe (pL (k + 1)) (n + 1) := by
          show _ <= (2 * pe (Found.Pnp3618.pPow (k + 1)) (n + 1) + 1) * ((n + 1) + pe (Found.Pnp3618.pPow (k + 1)) (n + 1))
          rw [Found.Pnp3622.pPow_eq]
          exact Nat.le_refl _
        have hL1 : 1 <= pe (pL (k + 1)) (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_add_right _ _))
        have hT1 : 1 <= (Found.Sn3455.srcF (n + 1) f).length := Nat.le_trans (Nat.le_succ 1) h2
        refine ⟨NN, y, ?_, hR, hI, fun hYes => ?_, fun hNo => ?_⟩
        · refine Nat.le_trans hN (Nat.le_trans (Found.Pnp3624.lin_tot _ _ _ _ hT1 (hc n)) (Nat.mul_le_mul_left _ ?_))
          show (n + 1 + 2) ^ c <= (Found.Pnp2507.lg (Found.Pnp3455.srcF (n + 1) f).length + 1) ^ (2 * c)
          rw [hm]
          exact sq3 n c
        · obtain ⟨V, hV, hf⟩ := Found.Pnp3625.yes_good (k + 1) n f hYes
          rw [hy, Found.Sn3567.out_yes n (pe (pL (k + 1)) (n + 1)) (pe (pl (k + 1)) (n + 1)) (pe (pM (k + 1)) (n + 1))
            (pe (pc (k + 1)) (n + 1)) 0 ((n + 1) ^ (k + 1)) (fun _ => []) f (Found.Pnp625.zs (n + 1)) hd
            (fun _ _ _ hz => by cases hz) (pe (pL (k + 1)) (n + 1) * pe (pl (k + 1)) (n + 1)) hL0 V hV hf]
          rfl
        · rw [hy, Found.Sn3567.out_no n (2 * n + 3) (n + 1) 15 ((n + 1) ^ (k + 1)) (pe (pL (k + 1)) (n + 1))
            (Found.Pnp3615.par_hkh n) (Found.Pnp3615.par_hN0 n) (pe (pl (k + 1)) (n + 1)) (pe (pc (k + 1)) (n + 1))
            (pe (pM (k + 1)) (n + 1)) 0 (pe (pL (k + 1)) (n + 1) * pe (pl (k + 1)) (n + 1))
            (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 63)) (Nat.le_add_left 64 _))
            (Found.Pnp3615.par_hcM _ hL1) (Found.Pnp3615.par_hM _ _ _) (Found.Pnp3615.par_hb _)
            (Found.Pnp625.zs (n + 1)) (Found.Pnp3615.par_hRl _ _) (Found.Pnp3615.par_hl _) hd hL0
            (fun _ => []) (fun _ _ _ hz => by cases hz) f
            (Found.Pnp3621.hno_of _ n f hNo _ (Found.Pnp3622.size_le (k + 1) n))
            (Found.Pnp3621.hno2_of _ n f hNo _ (Found.Pnp3622.L_le (k + 1) n))]
          rfl⟩

/-- **the promise lower bound gives P != NP.** -/
theorem o0_of_dec (k : Nat) (h : Found.Pnp3623.LBgapP k) : Found.Pnp2329.O0 :=
  Found.Pnp3623.o0_of_lbgapP k (2 * (k + 1) + 7) (magP_of_dec k) h

end Found.Pnp3633

#print axioms Found.Pnp3633.rep_len
#print axioms Found.Pnp3633.zs_len
#print axioms Found.Pnp3633.lgS
#print axioms Found.Pnp3633.sq3
#print axioms Found.Pnp3633.parts7
#print axioms Found.Pnp3633.magP_of_dec
#print axioms Found.Pnp3633.o0_of_dec
