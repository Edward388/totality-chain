/-
  ym/SlabInt — T45, CL1-b3, step 4b, route 3: cutting a box into two slabs.  The links are ordered as (inside of the first slab, inside
  of the second slab, the common boundary).
    iL        the integral over the first n links, as a polynomial in the remaining ones
    int_iL    ∫ over n + r links = ∫ over r links of iL n
    slab      **∫ F H = ∫ K_F K_H** when F does not depend on the inside of the second slab and H not on the inside of the first,
              K_F and K_H the integrals over the insides, functions of the boundary
    slab_cs   **(∫ F H)² ≤ ∫ K_F² · ∫ K_H²**
  The last two integrals are the partition functions of the doubled slabs when the kernels are symmetric; that identification for the
  lattice is not made here.  Lean 4 core only, no axioms.
-/
import ym.IntCS

namespace SlabInt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LeftInv LinkOut

/-! ## the first link -/

/-- equal values at the unit quaternions give equal integrals over the first link, also for different remaining links -/
theorem part_ext (F H : MP) (c c' : List (Nat → Q)) (h : ∀ ρ, n4 ρ = ratR.one → evC SU2.N F (qv ρ :: c) = evC SU2.N H (qv ρ :: c')) :
    evC SU2.N (partC SU2 haarSU2 F) c = evC SU2.N (partC SU2 haarSU2 H) c' := by
  rw [ev_partC SU2 haarSU2 HaarOKSU2.haar_ok, ev_partC SU2 haarSU2 HaarOKSU2.haar_ok]
  refine mom_unit (subst quatSub (specH SU2.N (restV SU2 c) F)) (subst quatSub (specH SU2.N (restV SU2 c') H))
    (MPIdent.vl_subst MPIdent.vl_quat _) (MPIdent.vl_subst MPIdent.vl_quat _) (fun ρ hρ => ?_)
  rw [ev_part, ev_part]
  exact h ρ hρ

theorem part_mul (F H : MP) (c : List (Nat → Q)) (k : Q) (h : ∀ ρ, n4 ρ = ratR.one → evC SU2.N F (qv ρ :: c) = k) :
    evC SU2.N (partC SU2 haarSU2 (mpMul F H)) c = ratR.mul k (evC SU2.N (partC SU2 haarSU2 H) c) := by
  refine (part_ext (mpMul F H) (mpMul (mpC k) H) c c (fun ρ hρ => ?_)).trans
    (partC_mulc SU2 haarSU2 HaarOKSU2.haar_ok (mpC k) H c k (fun σ => evP_C _ k))
  rw [evC_mul SU2, evC_mul SU2, h ρ hρ]
  exact congrArg (fun x => mulQ x _) (evP_C _ k).symm

/-! ## the first n links -/

def iL : Nat → MP → MP
  | 0, F => F
  | n + 1, F => iL n (partC SU2 haarSU2 F)

theorem int_iL (r : Nat) : ∀ (n : Nat) (F : MP), integN SU2 haarSU2 (n + r) F = integN SU2 haarSU2 r (iL n F)
  | 0, F => by
    rw [Nat.zero_add]
    rfl
  | n + 1, F => by
    rw [show n + 1 + r = (n + r) + 1 by lib_nat, integN_succ]
    exact int_iL r n (partC SU2 haarSU2 F)

theorem uc_nil : UC [] := fun _ h => nomatch h

theorem uc_app : ∀ u c : List (Nat → Q), UC u → UC c → UC (u ++ c)
  | [], _, _, h => h
  | σ :: u, c, hu, hc => fun τ ht => by
    cases ht with
    | head => exact hu σ (List.Mem.head _)
    | tail _ k => exact uc_app u c (fun x hx => hu x (List.Mem.tail _ hx)) hc τ k

/-- equal values give equal integrals, also for different remaining links -/
theorem iL_ext : ∀ (n : Nat) (F H : MP) (c c' : List (Nat → Q)),
    (∀ u : List (Nat → Q), u.length = n → UC u → evC SU2.N F (u ++ c) = evC SU2.N H (u ++ c')) → evC SU2.N (iL n F) c = evC SU2.N (iL n H) c'
  | 0, _, _, _, _, h => h [] rfl uc_nil
  | n + 1, F, H, c, c', h => iL_ext n (partC SU2 haarSU2 F) (partC SU2 haarSU2 H) c c' (fun u hl hu =>
      part_ext F H (u ++ c) (u ++ c') (fun ρ hρ => h (qv ρ :: u) (congrArg Nat.succ hl) (uc_cons ρ hρ u hu)))

theorem iL_const : ∀ (n : Nat) (F : MP) (c : List (Nat → Q)) (k : Q),
    (∀ u : List (Nat → Q), u.length = n → UC u → evC SU2.N F (u ++ c) = k) → evC SU2.N (iL n F) c = k
  | 0, _, _, _, h => h [] rfl uc_nil
  | n + 1, F, c, k, h => iL_const n (partC SU2 haarSU2 F) c k (fun u hl hu =>
      part_const F (u ++ c) k (fun ρ hρ => h (qv ρ :: u) (congrArg Nat.succ hl) (uc_cons ρ hρ u hu)))

/-- a factor that is constant in the first n links comes out -/
theorem iL_mul : ∀ (n : Nat) (F H : MP) (c : List (Nat → Q)) (k : Q),
    (∀ u : List (Nat → Q), u.length = n → UC u → evC SU2.N F (u ++ c) = k) → evC SU2.N (iL n (mpMul F H)) c = ratR.mul k (evC SU2.N (iL n H) c)
  | 0, F, H, c, k, h => by
    show evC SU2.N (mpMul F H) c = ratR.mul k (evC SU2.N H c)
    rw [evC_mul SU2, show evC SU2.N F c = k from h [] rfl uc_nil]
    rfl
  | n + 1, F, H, c, k, h => by
    refine (iL_ext n (partC SU2 haarSU2 (mpMul F H)) (mpMul (mpC k) (partC SU2 haarSU2 H)) c c (fun u hl hu => ?_)).trans
      (iL_mul n (mpC k) (partC SU2 haarSU2 H) c k (fun _ _ _ => evP_C _ k))
    rw [part_mul F H (u ++ c) k (fun ρ hρ => h (qv ρ :: u) (congrArg Nat.succ hl) (uc_cons ρ hρ u hu)), evC_mul SU2]
    exact congrArg (fun x => mulQ x _) (evP_C _ k).symm

/-! ## two slabs -/

/-- a list of n unit links -/
def rp : Nat → List (Nat → Q)
  | 0 => []
  | n + 1 => qv e1 :: rp n

theorem rp_len : ∀ n, (rp n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (rp_len n)

theorem rp_uc : ∀ n, UC (rp n)
  | 0 => uc_nil
  | n + 1 => uc_cons e1 e1_un (rp n) (rp_uc n)

/-- **two slabs with a common boundary** -/
theorem slab (n m r : Nat) (F H : MP)
    (hF : ∀ u v v' c : List (Nat → Q), u.length = n → v.length = m → v'.length = m → c.length = r → UC u → UC v → UC v' → UC c →
      evC SU2.N F (u ++ (v ++ c)) = evC SU2.N F (u ++ (v' ++ c)))
    (hH : ∀ u u' v c : List (Nat → Q), u.length = n → u'.length = n → v.length = m → c.length = r → UC u → UC u' → UC v → UC c →
      evC SU2.N H (u ++ (v ++ c)) = evC SU2.N H (u' ++ (v ++ c))) :
    integN SU2 haarSU2 (n + (m + r)) (mpMul F H) = integN SU2 haarSU2 r (mpMul (iL m (iL n F)) (iL m (iL n H))) := by
  rw [int_iL (m + r) n, int_iL r m]
  refine int_eq r _ _ (fun c hc uc => ?_)
  have a : ∀ v : List (Nat → Q), v.length = m → UC v → evC SU2.N (iL n (mpMul F H)) (v ++ c) = evC SU2.N (mpMul (iL n F) (iL n H)) (v ++ c) := fun v hv uv => by
    have k0 : ∀ u : List (Nat → Q), u.length = n → UC u → evC SU2.N H (u ++ (v ++ c)) = evC SU2.N H (rp n ++ (v ++ c)) := fun u hu uu =>
      hH u (rp n) v c hu (rp_len n) hv hc uu (rp_uc n) uv uc
    have k1 := iL_const n H (v ++ c) _ k0
    have sw := iL_ext n (mpMul F H) (mpMul H F) (v ++ c) (v ++ c) (fun u _ _ => by
      rw [evC_mul SU2, evC_mul SU2]
      exact ratR.mul_comm _ _)
    rw [sw, iL_mul n H F (v ++ c) _ k0, evC_mul SU2, k1]
    exact ratR.mul_comm _ _
  have b0 : ∀ v : List (Nat → Q), v.length = m → UC v → evC SU2.N (iL n F) (v ++ c) = evC SU2.N (iL n F) (rp m ++ c) := fun v hv uv =>
    iL_ext n F F (v ++ c) (rp m ++ c) (fun u hu uu => hF u v (rp m) c hu hv (rp_len m) hc uu uv (rp_uc m) uc)
  rw [iL_ext m (iL n (mpMul F H)) (mpMul (iL n F) (iL n H)) c c a, iL_mul m (iL n F) (iL n H) c _ b0, evC_mul SU2, iL_const m (iL n F) c _ b0]
  rfl

/-- **Cauchy–Schwarz for two slabs** -/
theorem slab_cs (n m r : Nat) (F H : MP)
    (hF : ∀ u v v' c : List (Nat → Q), u.length = n → v.length = m → v'.length = m → c.length = r → UC u → UC v → UC v' → UC c →
      evC SU2.N F (u ++ (v ++ c)) = evC SU2.N F (u ++ (v' ++ c)))
    (hH : ∀ u u' v c : List (Nat → Q), u.length = n → u'.length = n → v.length = m → c.length = r → UC u → UC u' → UC v → UC c →
      evC SU2.N H (u ++ (v ++ c)) = evC SU2.N H (u' ++ (v ++ c))) :
    ratO.le (ratR.mul (integN SU2 haarSU2 (n + (m + r)) (mpMul F H)) (integN SU2 haarSU2 (n + (m + r)) (mpMul F H)))
      (ratR.mul (integN SU2 haarSU2 r (mpMul (iL m (iL n F)) (iL m (iL n F)))) (integN SU2 haarSU2 r (mpMul (iL m (iL n H)) (iL m (iL n H))))) := by
  rw [slab n m r F H hF hH]
  exact IntCS.int_cs r _ _

end SlabInt

#print axioms SlabInt.int_iL
#print axioms SlabInt.iL_mul
#print axioms SlabInt.slab
#print axioms SlabInt.slab_cs
