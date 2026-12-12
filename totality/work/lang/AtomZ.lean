/-
  lang/AtomZ — T49 (residue fields without extensions): **an element of order n in the corner field of 𝔽_p[C_n]**.
  E = 𝔽_p[C_n] (n = m' + 2), all elements listed; if y^(M+2) = y for all y (lang/GrFrobPer), take u0 = g(1 − σ)
  (g(y) = y^(M+1)), u the greedy atom below u0 (lang/SubField); then uE has no zero divisors, p·u = 0, and
  z = uσ satisfies z^n = u, z ≠ u.
    instDecV', mem_of_complete, elsL, compL, sig, sig_pow, idem_pow, y1_ne, u0_ne, z_pow, z_ne
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SubField
import lang.GrFrobPer
import lang.CubicInst
import lang.FinList

namespace AtomZ

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing Frobenius SubField AtomList

instance instDecV' {R : Type} [DecidableEq R] : ∀ n, DecidableEq (V R n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd R (V R n) _ (instDecV' n)

theorem mem_of_complete {G : Type} [DecidableEq G] (l : List G) (hc : Complete LibInt.intR l) (z : G) : memL z l := by
  have hc1 : FinList.cnt z l = 1 := Int.ofNat.inj ((FinList.cnt_int z l).symm.trans (hc z))
  have key : ∀ l : List G, 1 ≤ FinList.cnt z l → memL z l := by
    intro l
    induction l with
    | nil => intro h; exact absurd h (Nat.not_succ_le_zero 0)
    | cons a l ih =>
      intro h
      by_cases e : a = z
      · exact Or.inl e.symm
      · right; apply ih
        have : FinList.cnt z (a :: l) = FinList.cnt z l := by
          show (if a = z then 1 else 0) + FinList.cnt z l = _
          rw [ite_neg' _ _ e, Nat.zero_add]
        rw [← this]; exact h
  exact key l (by rw [hc1]; exact Nat.le_refl 1)

def elsL {R : Type} (l : List R) : ∀ n, List (V R n)
  | 0 => [()]
  | n + 1 => CubicInst.prodL (elsL l n) l

theorem compL {R : Type} [DecidableEq R] (l : List R) (hl : Complete LibInt.intR l) : ∀ n, Complete LibInt.intR (elsL l n)
  | 0 => fun z => by
    show LibInt.intR.add (delta LibInt.intR () z) LibInt.intR.zero = LibInt.intR.one
    rfl
  | n + 1 => CubicInst.comp_prodL l (elsL l n) hl (compL l hl n)

variable (k' m' : Nat)

/-- σ = 1·σ^1. -/
def sig : V (Zp (k' + 1)) (m' + 1 + 1) := GroupRingFrob.mono (ring (k' + 1)) (m' + 1) (ring (m' + 1)).one (ring (k' + 1)).one

theorem sig_pow : pw (gring (ring (k' + 1)) (m' + 1)) (sig k' m') (m' + 1 + 1) = (gring (ring (k' + 1)) (m' + 1)).one := by
  unfold sig
  rw [GroupRingFrob.mono_pow, ZMod.char_p, TwoPower.pwone]
  exact GroupRing.ext (ring (k' + 1)) (m' + 1) _ _ (fun d => by
    rw [GroupRingFrob.gt_mono, (ring (k' + 1)).one_mul]
    show _ = gt (ring (k' + 1)) (m' + 1) (gone (ring (k' + 1)) (m' + 1)) d
    unfold gone
    rw [gt_tb])

theorem idem_pow {S : Type} (E : CRing S) (u : S) (hu : E.mul u u = u) : ∀ k, pw E u (k + 1) = u
  | 0 => E.one_mul u
  | k + 1 => by
    show E.mul (pw E u (k + 1)) u = u
    rw [idem_pow E u hu k, hu]

theorem y1_ne (_hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) :
    (gring (ring (k' + 1)) (m' + 1)).add (gring (ring (k' + 1)) (m' + 1)).one
      ((gring (ring (k' + 1)) (m' + 1)).neg (sig k' m')) ≠ (gring (ring (k' + 1)) (m' + 1)).zero := fun h => by
  have h1 := congrArg (fun v => gt (ring (k' + 1)) (m' + 1) v (ring (m' + 1)).zero) h
  have hne : (ring (m' + 1)).zero ≠ (ring (m' + 1)).one := fun e => by
    have e1 : (0 : Nat) = 1 := (congrArg Subtype.val e).trans (md_small (m' + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ m')))
    exact Nat.noConfusion e1
  have hv : gt (ring (k' + 1)) (m' + 1) ((gring (ring (k' + 1)) (m' + 1)).add (gring (ring (k' + 1)) (m' + 1)).one
      ((gring (ring (k' + 1)) (m' + 1)).neg (sig k' m'))) (ring (m' + 1)).zero = (ring (k' + 1)).one := by
    show gt (ring (k' + 1)) (m' + 1) (gadd (ring (k' + 1)) (m' + 1) (gone (ring (k' + 1)) (m' + 1))
      (gneg (ring (k' + 1)) (m' + 1) (sig k' m'))) (ring (m' + 1)).zero = _
    unfold gadd gneg gone sig
    rw [gt_tb, gt_tb, gt_tb, GroupRingFrob.gt_mono]
    unfold delta
    rw [ite_pos' _ _ rfl, ite_neg' _ _ hne]
    show (ring (k' + 1)).add (ring (k' + 1)).one ((ring (k' + 1)).neg ((ring (k' + 1)).mul (ring (k' + 1)).one (ring (k' + 1)).zero))
      = (ring (k' + 1)).one
    lib_ring
  have h0 : gt (ring (k' + 1)) (m' + 1) (gring (ring (k' + 1)) (m' + 1)).zero (ring (m' + 1)).zero = (ring (k' + 1)).zero :=
    gt_tb (ring (k' + 1)) (m' + 1) (fun _ => (ring (k' + 1)).zero) _
  have h2 : (ring (k' + 1)).one = (ring (k' + 1)).zero := hv.symm.trans (h1.trans h0)
  have e1 : (1 : Nat) = 0 := (md_small (k' + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ k'))).symm.trans (congrArg Subtype.val h2)
  exact Nat.noConfusion e1

variable {S : Type} (E : CRing S) (M : Nat)

theorem gp_ne (hM : ∀ y, pw E y (M + 1 + 1) = y) (y : S) (hy : y ≠ E.zero) : gp E M y ≠ E.zero := fun h => hy (by
  have e := hM y
  show y = E.zero
  calc y = E.mul (gp E M y) y := e.symm
    _ = E.mul E.zero y := by rw [h]
    _ = E.zero := DetChain.zero_mul' E y)

theorem z_pow (u : S) (hu : E.mul u u = u) (s : S) (n : Nat) (hs : pw E s (n + 1) = E.one) :
    pw E (E.mul u s) (n + 1) = u := by
  rw [Frobenius.pw_mul E, idem_pow E u hu n, hs, E.mul_comm, E.one_mul]

theorem z_ne (u u0 y : S) (hu0 : u ≠ E.zero) (huu0 : E.mul u u0 = u) (hu0y : u0 = gp E M y)
    (s : S) (hy : y = E.add E.one (E.neg s)) (hz : E.mul u s = u) : False := by
  apply hu0
  have hzy : E.mul u y = E.zero := by
    rw [hy]
    calc E.mul u (E.add E.one (E.neg s)) = E.add u (E.neg (E.mul u s)) := by lib_ring
      _ = E.zero := by rw [hz]; lib_ring
  calc u = E.mul u u0 := huu0.symm
    _ = E.mul u (E.mul (pw E y M) y) := by rw [hu0y]; rfl
    _ = E.mul (pw E y M) (E.mul u y) := by lib_ring
    _ = E.zero := by rw [hzy]; lib_ring

end AtomZ

#print axioms AtomZ.instDecV'
#print axioms AtomZ.mem_of_complete
#print axioms AtomZ.elsL
#print axioms AtomZ.compL
#print axioms AtomZ.sig
#print axioms AtomZ.sig_pow
#print axioms AtomZ.idem_pow
#print axioms AtomZ.y1_ne
#print axioms AtomZ.gp_ne
#print axioms AtomZ.z_pow
#print axioms AtomZ.z_ne
