/-
  lang/SymG — T49 (from A to α, step 4): **the global symbol operator on E = R[C_ℓ]/(N)**
    G(W) := Π_(i<ℓ−1) τ(g^i)(W)^(g^i)          (g ∈ 𝔽_ℓ with g^(ℓ−1) = 1; τ(d): u ↦ u^(d^(−1)))
  For g a generator this is Π_(k ∈ 𝔽_ℓ^×) τ_k(W)^(k^(−1)): for W = (α/·)-type elements it multiplies the symbols at
  all primes above q with equal weights. Properties:
    prodL, prodL_head, prodL_ext, rot1, shiftP      finite products Π_(i<n) F(i), cyclic shift for N-periodic F
    prodL_mul, prodL_pw, prodL_const, pw_add
    cd_one       (g^i)^(ℓ−2)·g^i = 1
    tau_comp     τ(d)∘τ(d') = τ(d'·d)
    tau_pw       τ(d)(W^n) = τ(d)(W)^n
    G_mul        G(W W') = G(W) G(W')
    G_u          G(u^T) = (u^T)^(ℓ−1)
    G_tau        W^ℓ = 1 ⇒ G(τ(g^s) W) = G(W)^((g^s)^(−1))
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycTau
import lib.RingTac
import lib.Semi

namespace SymG

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

section Prod

variable {S : Type} (E : CRing S)

theorem one_pw : ∀ t, pw E E.one t = E.one
  | 0 => rfl
  | t + 1 => by
    show E.mul (pw E E.one t) E.one = E.one
    rw [one_pw t]
    lib_ring

theorem pw3 (x : S) (a b c : Nat) : pw E (pw E (pw E x a) b) c = pw E (pw E x (a * c)) b := by
  rw [TwoPower.pwpow E (pw E x a) b c, TwoPower.pwpow E x a (b * c), TwoPower.pwpow E x (a * c) b]
  rw [show a * (b * c) = a * c * b by lib_nat]

/-- Π_(i<n) F(i). -/
def prodL (F : Nat → S) : Nat → S
  | 0 => E.one
  | n + 1 => E.mul (prodL F n) (F n)

theorem prodL_head (F : Nat → S) : ∀ n, prodL E F (n + 1) = E.mul (F 0) (prodL E (fun i => F (i + 1)) n)
  | 0 => by
    show E.mul E.one (F 0) = E.mul (F 0) E.one
    lib_ring
  | n + 1 => by
    show E.mul (prodL E F (n + 1)) (F (n + 1)) = E.mul (F 0) (E.mul (prodL E (fun i => F (i + 1)) n) (F (n + 1)))
    rw [prodL_head F n]
    lib_ring

theorem prodL_ext (F H : Nat → S) (h : ∀ i, F i = H i) : ∀ n, prodL E F n = prodL E H n
  | 0 => rfl
  | n + 1 => by
    show E.mul (prodL E F n) (F n) = E.mul (prodL E H n) (H n)
    rw [prodL_ext F H h n, h n]

theorem rot1 (F : Nat → S) : ∀ N, F N = F 0 → prodL E (fun i => F (i + 1)) N = prodL E F N
  | 0, _ => rfl
  | n + 1, hp => by
    rw [prodL_head E F n]
    show E.mul (prodL E (fun i => F (i + 1)) n) (F (n + 1)) = _
    rw [hp]
    lib_ring

/-- **cyclic shift**: F N-periodic ⇒ Π_(i<N) F(i + s) = Π_(i<N) F(i). -/
theorem shiftP (F : Nat → S) (N : Nat) (hper : ∀ i, F (i + N) = F i) : ∀ s, prodL E (fun i => F (i + s)) N = prodL E F N
  | 0 => rfl
  | s + 1 => by
    have h := rot1 E (fun i => F (i + s)) N (by
      show F (N + s) = F (0 + s)
      rw [show N + s = s + N by lib_nat, hper s, show 0 + s = s by lib_nat])
    have e : prodL E (fun i => F (i + (s + 1))) N = prodL E (fun i => (fun j => F (j + s)) (i + 1)) N :=
      prodL_ext E _ _ (fun i => by
        show F (i + (s + 1)) = F (i + 1 + s)
        rw [show i + (s + 1) = i + 1 + s by lib_nat]) N
    exact e.trans (h.trans (shiftP F N hper s))

theorem prodL_mul (F H : Nat → S) : ∀ n, prodL E (fun i => E.mul (F i) (H i)) n = E.mul (prodL E F n) (prodL E H n)
  | 0 => by
    show E.one = E.mul E.one E.one
    lib_ring
  | n + 1 => by
    show E.mul (prodL E (fun i => E.mul (F i) (H i)) n) (E.mul (F n) (H n))
      = E.mul (E.mul (prodL E F n) (F n)) (E.mul (prodL E H n) (H n))
    rw [prodL_mul F H n]
    lib_ring

theorem prodL_pw (F : Nat → S) (e : Nat) : ∀ n, prodL E (fun i => pw E (F i) e) n = pw E (prodL E F n) e
  | 0 => (one_pw E e).symm
  | n + 1 => by
    show E.mul (prodL E (fun i => pw E (F i) e) n) (pw E (F n) e) = pw E (E.mul (prodL E F n) (F n)) e
    rw [prodL_pw F e n, Frobenius.pw_mul]

theorem prodL_const (a : S) : ∀ n, prodL E (fun _ => a) n = pw E a n
  | 0 => rfl
  | n + 1 => by
    show E.mul (prodL E (fun _ => a) n) a = E.mul (pw E a n) a
    rw [prodL_const a n]

theorem pw_add (x : S) (a : Nat) : ∀ b, pw E x (a + b) = E.mul (pw E x a) (pw E x b)
  | 0 => by
    show pw E x a = E.mul (pw E x a) E.one
    lib_ring
  | b + 1 => by
    show E.mul (pw E x (a + b)) x = E.mul (pw E x a) (E.mul (pw E x b) x)
    rw [pw_add x a b]
    lib_ring

end Prod

section G

variable {R : Type} (K : CRing R) (n : Nat) (g : Zp (n + 1))
  (hg : pw (ring (n + 1)) g (n + 1) = (ring (n + 1)).one)

def dI (i : Nat) : Zp (n + 1) := pw (ring (n + 1)) g i
def cI (i : Nat) : Zp (n + 1) := pw (ring (n + 1)) (dI n g i) n

include hg in
theorem cd_one (i : Nat) : (ring (n + 1)).mul (cI n g i) (dI n g i) = (ring (n + 1)).one := by
  show pw (ring (n + 1)) (pw (ring (n + 1)) g i) (n + 1) = (ring (n + 1)).one
  rw [TwoPower.pwpow, show i * (n + 1) = (n + 1) * i by lib_nat, ← TwoPower.pwpow, hg]
  exact one_pw (ring (n + 1)) i

theorem dI_add (i s : Nat) : (ring (n + 1)).mul (dI n g s) (dI n g i) = dI n g (i + s) := by
  show (ring (n + 1)).mul (pw (ring (n + 1)) g s) (pw (ring (n + 1)) g i) = pw (ring (n + 1)) g (i + s)
  rw [pw_add (ring (n + 1)) g i s]
  lib_ring

include hg in
theorem dI_per (j : Nat) : dI n g (j + (n + 1)) = dI n g j := by
  show pw (ring (n + 1)) g (j + (n + 1)) = pw (ring (n + 1)) g j
  rw [pw_add (ring (n + 1)) g j (n + 1), hg]
  lib_ring

theorem tau_comp (d d' : Zp (n + 1)) (x : CycRing.C K (n + 1)) :
    CycTau.tau K (n + 1) d (CycTau.tau K (n + 1) d' x) = CycTau.tau K (n + 1) ((ring (n + 1)).mul d' d) x := by
  show CycTau.tau K (n + 1) d (CycRing.qmap K (n + 1) (CycGal.gsig K (n + 1) d' x.val)) = _
  rw [CycTau.tau_qmap]
  have e : CycGal.gsig K (n + 1) d (CycGal.gsig K (n + 1) d' x.val) = CycGal.gsig K (n + 1) ((ring (n + 1)).mul d' d) x.val :=
    ext K (n + 1) _ _ (fun b => by
      rw [CycGal.gt_gsig, CycGal.gt_gsig, CycGal.gt_gsig]
      rw [show (ring (n + 1)).mul ((ring (n + 1)).mul b d) d' = (ring (n + 1)).mul b ((ring (n + 1)).mul d' d) by lib_ring])
  rw [e]
  rfl

theorem tau_pw (c d : Zp (n + 1)) (hcd : (ring (n + 1)).mul c d = (ring (n + 1)).one) (W : CycRing.C K (n + 1)) (e : Nat) :
    CycTau.tau K (n + 1) d (pw (CycRing.cyc K (n + 1)) W e) = pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) d W) e :=
  CycTau.hom_pw (CycRing.cyc K (n + 1)) (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) d)
    (CycTau.tau_mul K (n + 1) c d hcd) (CycTau.tau_one K (n + 1) c d hcd) W e

/-- **the global symbol operator** G(W) = Π_(i<ℓ−1) τ(g^i)(W)^(g^i). -/
def G (W : CycRing.C K (n + 1)) : CycRing.C K (n + 1) :=
  prodL (CycRing.cyc K (n + 1)) (fun i => pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g i) W) (dI n g i).val) (n + 1)

include hg in
/-- **G is multiplicative**. -/
theorem G_mul (W W' : CycRing.C K (n + 1)) :
    G K n g ((CycRing.cyc K (n + 1)).mul W W') = (CycRing.cyc K (n + 1)).mul (G K n g W) (G K n g W') := by
  unfold G
  rw [← prodL_mul]
  exact prodL_ext _ _ _ (fun i => by
    show pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g i) ((CycRing.cyc K (n + 1)).mul W W')) (dI n g i).val = _
    rw [CycTau.tau_mul K (n + 1) (cI n g i) (dI n g i) (cd_one n g hg i), Frobenius.pw_mul]) _

include hg in
/-- **G(u^T) = (u^T)^(ℓ−1)**. -/
theorem G_u (T : Nat) :
    G K n g (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) T)
      = pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) T) (n + 1) := by
  unfold G
  rw [← prodL_const (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycUnit.u K (n + 1)) T) (n + 1)]
  exact prodL_ext _ _ _ (fun i => by
    have hcd := cd_one n g hg i
    rw [tau_pw K n (cI n g i) (dI n g i) hcd, CycTau.tau_u K (n + 1) (cI n g i) (dI n g i) hcd]
    rw [pw3]
    rw [← GEval.pw_md (CycRing.cyc K (n + 1)) (n + 1) _ (CycUnit.u_ell K (n + 1)) ((cI n g i).val * (dI n g i).val)]
    have e1 : md (n + 1) ((cI n g i).val * (dI n g i).val) = 1 := by
      have h := congrArg Subtype.val hcd
      exact h.trans (md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n)))
    rw [e1]
    show pw (CycRing.cyc K (n + 1)) ((CycRing.cyc K (n + 1)).mul (CycRing.cyc K (n + 1)).one (CycUnit.u K (n + 1))) T = _
    rw [(CycRing.cyc K (n + 1)).one_mul]) _

include hg in
/-- **G(τ(g^s) W) = G(W)^((g^s)^(−1))** when W^ℓ = 1. -/
theorem G_tau (s : Nat) (W : CycRing.C K (n + 1)) (hW : pw (CycRing.cyc K (n + 1)) W (n + 1 + 1) = (CycRing.cyc K (n + 1)).one) :
    G K n g (CycTau.tau K (n + 1) (dI n g s) W) = pw (CycRing.cyc K (n + 1)) (G K n g W) (cI n g s).val := by
  have hX : ∀ j, pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g j) W) (n + 1 + 1) = (CycRing.cyc K (n + 1)).one :=
    fun j => by
      rw [← tau_pw K n (cI n g j) (dI n g j) (cd_one n g hg j), hW]
      exact CycTau.tau_one K (n + 1) (cI n g j) (dI n g j) (cd_one n g hg j)
  let Kf : Nat → CycRing.C K (n + 1) := fun j =>
    pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g j) W) ((dI n g j).val * (cI n g s).val)
  have hfac : ∀ i, pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g i) (CycTau.tau K (n + 1) (dI n g s) W)) (dI n g i).val
      = Kf (i + s) := fun i => by
    show _ = pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g (i + s)) W) ((dI n g (i + s)).val * (cI n g s).val)
    rw [tau_comp, dI_add n g i s]
    rw [← GEval.pw_md (CycRing.cyc K (n + 1)) (n + 1) _ (hX (i + s)) ((dI n g (i + s)).val * (cI n g s).val)]
    have e : (ring (n + 1)).mul (dI n g (i + s)) (cI n g s) = dI n g i := by
      rw [← dI_add n g i s]
      have h1 := cd_one n g hg s
      calc (ring (n + 1)).mul ((ring (n + 1)).mul (dI n g s) (dI n g i)) (cI n g s)
          = (ring (n + 1)).mul ((ring (n + 1)).mul (cI n g s) (dI n g s)) (dI n g i) := by lib_ring
        _ = (ring (n + 1)).mul (ring (n + 1)).one (dI n g i) := by rw [h1]
        _ = dI n g i := by lib_ring
    have e2 : md (n + 1) ((dI n g (i + s)).val * (cI n g s).val) = (dI n g i).val := congrArg Subtype.val e
    rw [e2]
  have hper : ∀ j, Kf (j + (n + 1)) = Kf j := fun j => by
    show pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g (j + (n + 1))) W) ((dI n g (j + (n + 1))).val * (cI n g s).val)
      = pw (CycRing.cyc K (n + 1)) (CycTau.tau K (n + 1) (dI n g j) W) ((dI n g j).val * (cI n g s).val)
    rw [dI_per n g hg j]
  unfold G
  rw [prodL_ext _ _ (fun i => Kf (i + s)) hfac (n + 1), shiftP _ Kf (n + 1) hper s, ← prodL_pw]
  exact prodL_ext _ _ _ (fun j => (TwoPower.pwpow (CycRing.cyc K (n + 1)) _ _ _).symm) _

end G

end SymG

#print axioms SymG.one_pw
#print axioms SymG.pw3
#print axioms SymG.prodL_head
#print axioms SymG.prodL_ext
#print axioms SymG.rot1
#print axioms SymG.shiftP
#print axioms SymG.prodL_mul
#print axioms SymG.prodL_pw
#print axioms SymG.prodL_const
#print axioms SymG.pw_add
#print axioms SymG.cd_one
#print axioms SymG.dI_add
#print axioms SymG.dI_per
#print axioms SymG.tau_comp
#print axioms SymG.tau_pw
#print axioms SymG.G_mul
#print axioms SymG.G_u
#print axioms SymG.G_tau
