/-
  T330 piece 3645. found/Pnp3645 -- H67 route (i), UConv step u2e-4: the wrapper's step bound and UConv2.
  The wrapper of Pnp3644 stops within WB |x| steps. With the promise bound Tf N = N (lg N + 1)^c of UDecP, WB n is at
  most (n + 2) pe Etot (lg n) for one polynomial expression Etot in lg n (wb_tb; the counter scan, the test call and the
  call of D are each linear in n with a factor polynomial in lg n: cd_le, cdn_le, p1_le, wb_arith), and pe_pow
  (Pnp3624) turns pe Etot y into (y + 2)^c'. So every near-linear promise decider of Pnp3623 becomes a decider on
  every input within TB c' = (N + 2)(lg N + 2)^c' steps (uconv2), MagP gives MagU2 (magU2), and P != NP follows from
  the corrected uniform gap lower bound LBgapU2 (o0_of_lbgapU2'). LBgapU2 stays a theorem hypothesis only.
    * cd_le, cdn_le, p1_le, le2, wb_arith, xp1, xp2, powE, pe_powE, callBE, bodyBE, callDE, pe_callBE, pe_bodyBE,
      pe_callDE, P2E, Etot, pe_Etot, wb_tb, cf_tdp, uconv2, magU2, o0_of_lbgapU2'.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3644
import found.Pnp3642
import found.Pnp3635
import found.Pnp3624
import found.Pnp3633
import lib.Semi

namespace Found.Pnp3645
set_option autoImplicit false
open Found.Pnp3 (PE pe comp pe_comp)
open Found.Pnp2507 (lg)
open Found.Pnp3577 (callD)
open Found.Pnp3366 (bodyB)
open Found.Owf170 (callB)
open Found.Owf219 (CompF cf_comp cf_id)
open Found.Owf37 (dp)
open Found.Pnp3644 (WB wrapP wrap_run)

theorem cd_le (Y m K : Nat) : callD Y m K <= (Y + m + 1) * (K + 8) := by
  have h1 : m + ((3 * (Y + m) + 1) + (3 * (Y + m) + 1)) <= (Y + m) + ((3 * (Y + m) + 1) + (3 * (Y + m) + 1)) :=
    Nat.add_le_add_right (Nat.le_add_left m Y) _
  have e1 : (Y + m) + ((3 * (Y + m) + 1) + (3 * (Y + m) + 1)) + (Y + m + 1) * (K + 1) + 5 = (Y + m + 1) * (K + 8) := by
    lib_nat
  show m + ((3 * (Y + m) + 1) + (3 * (Y + m) + 1)) + (Y + m + 1) * (K + 1) <= (Y + m + 1) * (K + 8)
  rw [← e1]
  exact Nat.le_trans (Nat.add_le_add_right h1 _) (Nat.le_add_right _ 5)

theorem cdn_le (n Q K : Nat) : callD n (n * Q) K <= (n + 2) * ((Q + 1) * (K + 8)) := by
  have e1 : (n + 2) * (Q + 1) = (n + n * Q + 1) + (2 * Q + 1) := by lib_nat
  have h1 : n + n * Q + 1 <= (n + 2) * (Q + 1) := by
    rw [e1]
    exact Nat.le_add_right _ _
  have e2 : (n + 2) * (Q + 1) * (K + 8) = (n + 2) * ((Q + 1) * (K + 8)) := by lib_nat
  rw [← e2]
  exact Nat.le_trans (cd_le n (n * Q) K) (Nat.mul_le_mul_right (K + 8) h1)

theorem p1_le (n B : Nat) : 10 * n + 3 + ((B + 2) * n + 1) <= (n + 2) * (B + 13) := by
  have e : (n + 2) * (B + 13) = (10 * n + 3 + ((B + 2) * n + 1)) + (n + 2 * B + 22) := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem le2 (n a : Nat) : a <= (n + 2) * a := by
  have e : (n + 2) * a = a + (n + 1) * a := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

theorem wb_arith (n B P Q K C : Nat) (hC : C <= (n + 2) * ((Q + 1) * (K + 8))) :
    (10 * n + 3 + ((B + 2) * n + 1)) + P + 1 + ((3 * n + 1) + (3 * n + 1) + C) <=
      (n + 2) * ((B + 13) + P + 7 + (Q + 1) * (K + 8)) := by
  have e1 : (10 * n + 3 + ((B + 2) * n + 1)) + P + 1 + ((3 * n + 1) + (3 * n + 1) + C) =
      (10 * n + 3 + ((B + 2) * n + 1)) + P + (6 * n + 3) + C := by lib_nat
  have e2 : (n + 2) * ((B + 13) + P + 7 + (Q + 1) * (K + 8)) =
      (n + 2) * (B + 13) + (n + 2) * P + ((6 * n + 3) + (n + 11)) + (n + 2) * ((Q + 1) * (K + 8)) := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (p1_le n B) (le2 n P)) (Nat.le_add_right _ _)) hC

def xp1 : PE := .add .x (.c 1)
def xp2 : PE := .add .x (.c 2)

def powE : Nat -> PE
  | 0 => .c 1
  | c + 1 => .mul (powE c) xp1

theorem pe_powE (y : Nat) : forall c : Nat, pe (powE c) y = (y + 1) ^ c
  | 0 => rfl
  | c + 1 => by
    show pe (powE c) y * (y + 1) = (y + 1) ^ (c + 1)
    rw [pe_powE y c]
    rfl

def callBE (Y m : PE) (K : Nat) : PE :=
  .add (.add (.add (.add m m) (.c 2)) (.add (.add (.mul (.c 3) m) (.c 1)) (.add (.mul (.c 3) m) (.c 1))))
    (.mul (.add (.add (.add Y m) (.add (.add m m) (.c 2))) (.c 1)) (.c (K + 1)))

theorem pe_callBE (Y m : PE) (K y : Nat) : pe (callBE Y m K) y = callB (pe Y y) (pe m y) K := rfl

def bodyBE (L m H : PE) (K : Nat) : PE :=
  .add (.add (.add (.add (.add (.add (.mul (.c 3) L) (.c 1)) (.add (.mul (.c 3) L) (.c 1))) (.c 1)) m)
    (callBE (.add L (.c 1)) m K)) (.add (.add (.mul (.c 3) H) (.c 1)) (.add (.mul (.c 3) H) (.c 1)))

theorem pe_bodyBE (L m H : PE) (K y : Nat) : pe (bodyBE L m H K) y = bodyB (pe L y) (pe m y) (pe H y) K := rfl

def callDE (Y m : PE) (K : Nat) : PE :=
  .add (.add m (.add (.add (.mul (.c 3) (.add Y m)) (.c 1)) (.add (.mul (.c 3) (.add Y m)) (.c 1))))
    (.mul (.add (.add Y m) (.c 1)) (.c (K + 1)))

theorem pe_callDE (Y m : PE) (K y : Nat) : pe (callDE Y m K) y = callD (pe Y y) (pe m y) K := rfl

def P2E (eT : PE) (KT : Nat) : PE :=
  .add (.add (.add (.add (.add (.add (.mul (.c 3) xp1) (.c 1)) (.add (.mul (.c 3) xp1) (.c 1))) (.c 1))
    (callDE xp2 (comp eT xp2) KT)) (.add (.add (.mul (.c 3) (.c 1)) (.c 1)) (.add (.mul (.c 3) (.c 1)) (.c 1)))) (.c 1)

/-- the polynomial expression in lg n bounding the wrapper's steps divided by n + 2. -/
def Etot (eC eT : PE) (KC KT KD c : Nat) : PE :=
  .add (.add (.add (.add (bodyBE xp1 (comp eC xp2) xp1 KC) (.c 13)) (P2E eT KT)) (.c 7))
    (.mul (.add (powE c) (.c 1)) (.c (KD + 8)))

theorem pe_Etot (eC eT : PE) (KC KT KD c y : Nat) : pe (Etot eC eT KC KT KD c) y =
    (bodyB (y + 1) (pe eC (y + 2)) (y + 1) KC + 13) +
    ((((3 * (y + 1) + 1) + (3 * (y + 1) + 1) + 1) + callD (y + 2) (pe eT (y + 2)) KT +
      ((3 * 1 + 1) + (3 * 1 + 1)) + 1)) + 7 + ((y + 1) ^ c + 1) * (KD + 8) := by
  show (bodyB (y + 1) (pe (comp eC xp2) y) (y + 1) KC + 13) +
    ((((3 * (y + 1) + 1) + (3 * (y + 1) + 1) + 1) + callD (y + 2) (pe (comp eT xp2) y) KT +
      ((3 * 1 + 1) + (3 * 1 + 1)) + 1)) + 7 + (pe (powE c) y + 1) * (KD + 8) = _
  rw [pe_comp, pe_comp, pe_powE]
  rfl

/-- **the wrapper's steps are at most (n + 2) pe Etot (lg n).** -/
theorem wb_tb (eC eT : PE) (KC KT KD c n : Nat) :
    WB eC eT KC KT KD (fun N => N * (lg N + 1) ^ c) n <= (n + 2) * pe (Etot eC eT KC KT KD c) (lg n) := by
  rw [pe_Etot]
  exact wb_arith n _ _ _ KD _ (cdn_le n ((lg n + 1) ^ c) KD)

theorem cf_tdp (P : List Bool -> Prop) : CompF P (fun v => Found.Pnp3638.tstC (dp 1 v)) :=
  cf_comp P (fun _ => True) _ Found.Pnp3638.tstC
    (Found.Owf275.cf_dp2 P (fun _ => Found.Pnp23.tr 1) (fun z => z) (Found.Pnp271.cf_const P (Found.Pnp23.tr 1)) (cf_id P)
      (fun _ => 1) (fun _ _ => rfl))
    (Found.Pnp3638.cf_tstC _) (fun _ _ => True.intro)

/-- **UConv2: a near-linear promise decider extends to every input.** -/
theorem uconv2 (k K : Nat) : Found.Pnp3642.UConv2 k K := fun c hP =>
  match hP with
  | ⟨D, hD⟩ =>
    match Found.Pnp3352.rm_of_cf (fun _ => True) Found.Pnp3637.stepC (Found.Pnp3637.cf_stepC _),
      Found.Pnp3352.rm_of_cf (fun _ => True) _ (cf_tdp (fun _ => True)) with
    | ⟨FC, eC, hC⟩, ⟨FT, eT, hT⟩ =>
      match Found.Pnp3624.pe_pow (Etot eC eT (Found.Owf127.maxR FC + 17) (Found.Owf127.maxR FT + 17)
          (Found.Owf127.maxR D + 17) c) with
      | ⟨c', hc'⟩ => ⟨c', wrapP FC FT D, fun x =>
        match wrap_run FC FT D eC eT hC hT _ _ (fun N => N * (lg N + 1) ^ c) (Found.Pnp3635.yes_pl k) hD x with
        | ⟨N, R, hN, r, i, hy, hn⟩ => ⟨N, R, Nat.le_trans hN (Nat.le_trans (wb_tb eC eT _ _ _ c x.length)
            (Nat.mul_le_mul_left (x.length + 2) (hc' (lg x.length)))), r, i, hy, hn⟩⟩

theorem magU2 (k K : Nat) (hm : Found.Pnp3623.MagP k K) : Found.Pnp3642.MagU2 k K :=
  Found.Pnp3642.magU2_of_magP k K hm (uconv2 k K)

/-- **P != NP from the corrected uniform gap lower bound** (LBgapU2 a theorem hypothesis only). -/
theorem o0_of_lbgapU2' (k : Nat) (h : Found.Pnp3642.LBgapU2 k) : Found.Pnp2329.O0 :=
  Found.Pnp3642.o0_of_lbgapU2 k (2 * (k + 1) + 7) (magU2 k _ (Found.Pnp3633.magP_of_dec k)) h

end Found.Pnp3645

#print axioms Found.Pnp3645.cd_le
#print axioms Found.Pnp3645.cdn_le
#print axioms Found.Pnp3645.p1_le
#print axioms Found.Pnp3645.le2
#print axioms Found.Pnp3645.wb_arith
#print axioms Found.Pnp3645.pe_powE
#print axioms Found.Pnp3645.pe_callBE
#print axioms Found.Pnp3645.pe_bodyBE
#print axioms Found.Pnp3645.pe_callDE
#print axioms Found.Pnp3645.pe_Etot
#print axioms Found.Pnp3645.wb_tb
#print axioms Found.Pnp3645.cf_tdp
#print axioms Found.Pnp3645.uconv2
#print axioms Found.Pnp3645.magU2
#print axioms Found.Pnp3645.o0_of_lbgapU2'
