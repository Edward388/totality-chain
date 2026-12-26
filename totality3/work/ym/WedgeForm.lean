/-
  ym/WedgeForm — T45, CL1-b3 step 4b and CL3, route (1), step 14: the change of an inserted trace as a quadratic form on a wedge.
  k and h are symmetric kernels on slices of S links and Φ(x; p, q, y) = k(x, p) h(y, q) − k(x, q) h(y, p).
    rot         the exchange of two blocks of different lengths in a Haar integral
    inner       the integral over p, q, y of Φ(x; p, q, y) Φ(z; p, q, y) is 2 (k∘k (x, z) tr (h∘h) − k∘h∘h∘k (x, z))
    ip_wedge    ∬ Φ² = 2 (tr (k∘k) tr (h∘h) − tr (k∘h∘h∘k))
    m2_wedge    **for a symmetric kernel A the form of A at Φ is 2 (tr (A∘k∘k) tr (h∘h) − tr (A∘k∘h∘h∘k))**
    wedge_pow   if |A| ≤ V' pointwise, then
                (tr (A k²) tr h² − tr (A k h h k))^(2^j) ≤ (tr k² tr h² − tr (k h h k))^(2^j) tr V'^(2^j), j ≥ 1
    kp_pow      **the same for powers of one kernel V: with K_n the kernel of n steps,
                (tr (A K_2a) tr K_2b − tr (A K_(2a+2b)))^(2^j) ≤ (tr K_2a tr K_2b − tr K_(2a+2b))^(2^j) tr V'^(2^j)**
  The left side is the change of the insertion of A when 2b more steps are added.  No constant depends on the slice.
  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.OpPow
import ym.WedgeLoss
import ym.GBox

namespace WedgeForm

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux Unroll Recode
open IntCS (lin ev_lin)
open GramCorr (int_l)
open WedgeLoss (ap3 lnap ip4 Fi fi_val fi_int hf hf_id)
open OpPow (evm rA rX rZ vA vX vZ m2 ip Dom sqk pow_dom cmp_sy pw_mul)
open TimeDecay (pw pw_nn)

/-! ## the exchange of two blocks -/

def sw {K L : Type} : Sum K L → Sum L K
  | .inl k => .inr k
  | .inr l => .inl l

/-- the numbering with the second block first -/
def cr (a b : Nat) : Cod (Sum Nat Nat) (Vs (fun k => k < a) (fun k => k < b)) (a + b) :=
  GBox.ccast (Nat.add_comm b a) (cmap (csum (cnat b) (cnat a)) sw sw
    (fun k hk => by cases k with | inl _ => exact hk | inr _ => exact hk) (fun k hk => by cases k with | inl _ => exact hk | inr _ => exact hk)
    (fun k _ => by cases k with | inl _ => rfl | inr _ => rfl) (fun k _ => by cases k with | inl _ => rfl | inr _ => rfl))

def rtp (a b : Nat) (F : MP) : MP := rd (a + b) [(b, a), (0, b)] F

theorem rot (a b : Nat) (F : MP) : integN SU2 haarSU2 (a + b) F = integN SU2 haarSU2 a (iL b (rtp a b F)) := by
  have e : ∀ H : MP, integN SU2 haarSU2 (a + b) H = integN SU2 haarSU2 a (iL b H) := fun H => by
    rw [Nat.add_comm a b]
    exact int_iL a b H
  rw [← e]
  refine int_recode (cr a b) (csum (cnat a) (cnat b)) F (rtp a b F) (fun c c' hc hc' uc _ hk => ?_)
  obtain ⟨u, v, ec, hu, hv, _, _⟩ := split a b c hc uc
  have g1 : ∀ e, e < a → gt c' (b + e) = gt u e := fun e he => by
    have q : gt c' (b + e) = gt c e := hk (.inl e) he
    rw [q, ec]
    exact gt_lo u v e (by rw [hu]; exact he)
  have g2 : ∀ e, e < b → gt c' (0 + e) = gt v e := fun e he => by
    have q : gt c' e = gt c (a + e) := hk (.inr e) he
    have q2 := gt_hi u v e
    rw [hu] at q2
    rw [Nat.zero_add, q, ec]
    exact q2
  have r := rd_val F c' (a + b) hc' [(b, a), (0, b)] [u, v] ⟨hu, g1, hv, g2, trivial⟩
  exact ((congrArg (evC SU2.N F) (ec.trans (OpPow.ecat u v))).trans r.symm)

theorem rot_val (a b : Nat) (F : MP) (u v : Cf) (hu : u.length = a) (hv : v.length = b) : evC SU2.N (rtp a b F) (v ++ u) = evC SU2.N F (u ++ v) := by
  have g1 : ∀ e, e < a → gt (v ++ u) (b + e) = gt u e := fun e _ => by
    have q := gt_hi v u e
    rw [hv] at q
    exact q
  have g2 : ∀ e, e < b → gt (v ++ u) (0 + e) = gt v e := fun e he => by
    rw [Nat.zero_add]
    exact gt_lo v u e (by rw [hv]; exact he)
  have r := rd_val F (v ++ u) (a + b) (by rw [lnap, hu, hv, Nat.add_comm]) [(b, a), (0, b)] [u, v] ⟨hu, g1, hv, g2, trivial⟩
  exact r.trans (congrArg (evC SU2.N F) (OpPow.ecat u v).symm)

/-! ## the wedge -/

def two : Q := ratR.add ratR.one ratR.one

section
variable (S : Nat) (k h : MP)

/-- the product k h h k -/
def Ct : MP := cmp S (cmp S k h) (cmp S h k)

/-- the wedge Φ(x; p, q, y) -/
def Ph : MP := lin ratR.one (ratR.neg ratR.one) (mpMul (pk S 4 0 1 k) (pk S 4 3 2 h)) (mpMul (pk S 4 0 2 k) (pk S 4 3 1 h))

/-- its value -/
def pv (x p q y : Cf) : Q := ratR.add (ratR.mul (evC SU2.N k (cat [x, p])) (evC SU2.N h (cat [y, q]))) (ratR.neg (ratR.mul (evC SU2.N k (cat [x, q])) (evC SU2.N h (cat [y, p]))))

theorem ph_val (x p q y : Cf) (hx : x.length = S) (hp : p.length = S) (hq : q.length = S) (hy : y.length = S) : evC SU2.N (Ph S k h) (x ++ (p ++ (q ++ y))) = pv k h x p q y := by
  have b : Bk S [x, p, q, y] := b4 hx hp hq hy
  have p01 := pk_val S [x, p, q, y] 0 1 k b (show 0 < 4 by decide) (show 1 < 4 by decide) hx hp
  have p02 := pk_val S [x, p, q, y] 0 2 k b (show 0 < 4 by decide) (show 2 < 4 by decide) hx hq
  have p32 := pk_val S [x, p, q, y] 3 2 h b (show 3 < 4 by decide) (show 2 < 4 by decide) hy hq
  have p31 := pk_val S [x, p, q, y] 3 1 h b (show 3 < 4 by decide) (show 1 < 4 by decide) hy hp
  have e : x ++ (p ++ (q ++ y)) = cat [x, p, q, y] := by
    show _ = x ++ (p ++ (q ++ (y ++ [])))
    rw [apnil]
  rw [e]
  show evC SU2.N (lin ratR.one (ratR.neg ratR.one) (mpMul (pk S 4 0 1 k) (pk S 4 3 2 h)) (mpMul (pk S 4 0 2 k) (pk S 4 3 1 h))) (cat [x, p, q, y]) = _
  rw [ev_lin, evm, evm]
  have p01' : evC SU2.N (pk S 4 0 1 k) (cat [x, p, q, y]) = evC SU2.N k (cat [x, p]) := p01
  have p02' : evC SU2.N (pk S 4 0 2 k) (cat [x, p, q, y]) = evC SU2.N k (cat [x, q]) := p02
  have p32' : evC SU2.N (pk S 4 3 2 h) (cat [x, p, q, y]) = evC SU2.N h (cat [y, q]) := p32
  have p31' : evC SU2.N (pk S 4 3 1 h) (cat [x, p, q, y]) = evC SU2.N h (cat [y, p]) := p31
  rw [p01', p02', p32', p31']
  unfold pv
  generalize ratR.mul (evC SU2.N k (cat [x, p])) (evC SU2.N h (cat [y, q])) = u
  generalize ratR.mul (evC SU2.N k (cat [x, q])) (evC SU2.N h (cat [y, p])) = v
  lib_ring

variable (hk : Sy S k) (hh : Sy S h)
include hk hh

theorem ct_sy : Sy S (Ct S k h) := fun x y hx hy ux uy => iL_ext S _ _ _ _ (fun z hz uz => by
  rw [cmp_in S (cmp S k h) (cmp S h k) z x y hz hx hy, cmp_in S (cmp S k h) (cmp S h k) z y x hz hy hx, cmp_tr S k h hk hh x z hx hz ux uz, cmp_tr S k h hk hh y z hy hz uy uz]
  exact ratR.mul_comm _ _)

/-- **the integral over the three blocks of the wedge** -/
theorem inner (P : MP) (c : Cf) (κ : Q) (x z : Cf) (hx : x.length = S) (hz : z.length = S) (ux : UC x) (uz : UC z)
    (hP : ∀ p q y : Cf, p.length = S → q.length = S → y.length = S → UC p → UC q → UC y → evC SU2.N P ((p ++ (q ++ y)) ++ c) = ratR.mul κ (ratR.mul (pv k h x p q y) (pv k h z p q y))) :
    evC SU2.N (iL (S + S + S) P) c = ratR.mul κ (ratR.mul two (ratR.add (ratR.mul (evC SU2.N (cmp S k k) (cat [x, z])) (tr S (cmp S h h))) (ratR.neg (evC SU2.N (Ct S k h) (cat [x, z]))))) := by
  rw [iL_add S (S + S) P, iL_fz]
  refine (int_eq S _ (lin (ratR.mul (ratR.mul κ two) (evC SU2.N (cmp S k k) (cat [x, z]))) (ratR.neg (ratR.mul κ two)) (pk S 1 0 0 (cmp S h h)) (Fi S (cmp S k h) (cmp S h k) x z)) (fun y hy uy => ?_)).trans ?_
  · rw [fz_val S c y _ hy, iL_fz, ev_lin, pk1 S _ y hy, fi_val S _ _ x z y hx hz hy]
    refine (ip4 S (fz (S + S) (y ++ c) P) (Fi S k k x z) (Fi S k h x y) (Fi S h k y z) (Fi S h h y y) (Fi S h h y y) (Fi S h k y z) (Fi S k h x y) (Fi S k k x z) κ (ratR.neg κ) (ratR.neg κ) κ
      (fun p q hp hq up uq => ?_)).trans ?_
    · have as : (p ++ q) ++ (y ++ c) = (p ++ (q ++ y)) ++ c := by rw [ap3 p q, ap3 p (q ++ y), ap3 q y]
      rw [fz_val (S + S) (y ++ c) (p ++ q) P (by rw [lnap, hp, hq]), as, hP p q y hp hq hy up uq uy,
        fi_val S k k x z p hx hz hp, fi_val S k h x y p hx hy hp, fi_val S h k y z p hy hz hp, fi_val S h h y y p hy hy hp,
        fi_val S h h y y q hy hy hq, fi_val S h k y z q hy hz hq, fi_val S k h x y q hx hy hq, fi_val S k k x z q hx hz hq]
      unfold WedgeLoss.ev pv
      rw [hk p z hp hz up uz, hk q z hq hz uq uz, hh p y hp hy up uy, hh q y hq hy uq uy]
      generalize evC SU2.N k (cat [x, p]) = a1
      generalize evC SU2.N k (cat [x, q]) = a2
      generalize evC SU2.N k (cat [z, p]) = a3
      generalize evC SU2.N k (cat [z, q]) = a4
      generalize evC SU2.N h (cat [y, p]) = b1
      generalize evC SU2.N h (cat [y, q]) = b2
      lib_ring
    · rw [fi_int, fi_int, fi_int, fi_int]
      unfold WedgeLoss.ev two
      generalize evC SU2.N (cmp S k k) (cat [x, z]) = a1
      generalize evC SU2.N (cmp S h h) (cat [y, y]) = a2
      generalize evC SU2.N (cmp S k h) (cat [x, y]) = a3
      generalize evC SU2.N (cmp S h k) (cat [y, z]) = a4
      lib_ring
  · rw [int_l, fi_int]
    show ratR.add (ratR.mul _ (tr S (cmp S h h))) (ratR.mul _ (evC SU2.N (Ct S k h) (cat [x, z]))) = _
    generalize evC SU2.N (cmp S k k) (cat [x, z]) = a1
    generalize evC SU2.N (Ct S k h) (cat [x, z]) = a2
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring

theorem len3' (p q y : Cf) (hp : p.length = S) (hq : q.length = S) (hy : y.length = S) : (p ++ (q ++ y)).length = S + S + S := by
  rw [lnap, lnap, hp, hq, hy, Nat.add_assoc]

/-- **∬ Φ²** -/
theorem ip_wedge : ip S (S + S + S) (Ph S k h) (Ph S k h) = ratR.mul two (ratR.add (ratR.mul (tr S (cmp S k k)) (tr S (cmp S h h))) (ratR.neg (tr S (Ct S k h)))) := by
  unfold ip
  rw [rot S (S + S + S)]
  refine (int_eq S _ (lin (ratR.mul two (tr S (cmp S h h))) (ratR.neg two) (pk S 1 0 0 (cmp S k k)) (pk S 1 0 0 (Ct S k h))) (fun x hx ux => ?_)).trans ?_
  · rw [inner S k h hk hh _ x ratR.one x x hx hx ux ux (fun p q y hp hq hy _ _ _ => by
      rw [rot_val S (S + S + S) _ x (p ++ (q ++ y)) hx (len3' S k h hk hh p q y hp hq hy), evm, ph_val S k h x p q y hx hp hq hy]
      exact (ratR.one_mul _).symm), ev_lin, pk1 S _ x hx, pk1 S _ x hx]
    generalize evC SU2.N (cmp S k k) (cat [x, x]) = a1
    generalize evC SU2.N (Ct S k h) (cat [x, x]) = a2
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring
  · rw [int_l]
    show ratR.add (ratR.mul _ (tr S (cmp S k k))) (ratR.mul _ (tr S (Ct S k h))) = _
    generalize tr S (cmp S k k) = a1
    generalize tr S (Ct S k h) = a2
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring

/-- **the form of A at the wedge** -/
theorem m2_wedge (A : MP) (hA : Sy S A) : m2 S (S + S + S) (Ph S k h) (Ph S k h) A =
    ratR.mul two (ratR.add (ratR.mul (tr S (cmp S A (cmp S k k))) (tr S (cmp S h h))) (ratR.neg (tr S (cmp S A (Ct S k h))))) := by
  unfold m2
  have e : ∀ H : MP, integN SU2 haarSU2 (S + (S + (S + S + S))) H = integN SU2 haarSU2 ((S + S) + (S + S + S)) H := fun H => by rw [Nat.add_assoc S S (S + S + S)]
  rw [e, rot (S + S) (S + S + S)]
  refine (int_eq (S + S) _ (lin (ratR.mul two (tr S (cmp S h h))) (ratR.neg two) (mpMul A (cmp S k k)) (mpMul A (Ct S k h))) (fun c hc uc => ?_)).trans ?_
  · obtain ⟨z, x, ec, hz, hx, uz, ux⟩ := split S S c hc uc
    rw [inner S k h hk hh _ c (evC SU2.N A (cat [z, x])) x z hx hz ux uz (fun p q y hp hq hy _ _ _ => by
      have lw := len3' S k h hk hh p q y hp hq hy
      rw [rot_val (S + S) (S + S + S) _ c (p ++ (q ++ y)) hc lw, ec, ap3 z x, evm, evm, vX S _ z x _ hz hx lw, vA S _ z x _ hz hx lw, vZ S _ z x _ hz hx lw,
        ph_val S k h x p q y hx hp hq hy, ph_val S k h z p q y hz hp hq hy]
      generalize pv k h x p q y = a
      generalize pv k h z p q y = b
      generalize evC SU2.N A (cat [z, x]) = d
      lib_ring), ev_lin, evm, evm, ec, OpPow.ecat z x, cmp_sy S k hk x z hx hz ux uz, ct_sy S k h hk hh x z hx hz ux uz]
    generalize evC SU2.N (cmp S k k) (cat [z, x]) = a1
    generalize evC SU2.N (Ct S k h) (cat [z, x]) = a2
    generalize evC SU2.N A (cat [z, x]) = a4
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring
  · rw [int_l, ← tr_cmp S A _ hA, ← tr_cmp S A _ hA]
    generalize tr S (cmp S A (cmp S k k)) = a1
    generalize tr S (cmp S A (Ct S k h)) = a2
    generalize tr S (cmp S h h) = a3
    generalize two = t
    lib_ring

/-- **the change of the insertion against the traces** -/
theorem wedge_pow (A V' : MP) (hA : Sy S A) (hd : Dom S A V') (j : Nat) :
    ratO.le (pw (ratR.add (ratR.mul (tr S (cmp S A (cmp S k k))) (tr S (cmp S h h))) (ratR.neg (tr S (cmp S A (Ct S k h))))) (j + 1))
      (ratR.mul (pw (ratR.add (ratR.mul (tr S (cmp S k k)) (tr S (cmp S h h))) (ratR.neg (tr S (Ct S k h)))) (j + 1)) (tr S (sqk S V' (j + 1)))) := by
  have q := pow_dom S (S + S + S) (Ph S k h) A V' hA hd j
  rw [m2_wedge S k h hk hh A hA, ip_wedge S k h hk hh] at q
  have hfn : ratO.le ratR.zero (pw hf (j + 1)) := SphPos.sq0 _
  have e : ∀ t : Q, pw t (j + 1) = ratR.mul (pw hf (j + 1)) (pw (ratR.mul two t) (j + 1)) := fun t => by
    rw [← pw_mul]
    refine congrArg (fun s => TimeDecay.pw s (j + 1)) ((hf_id t).symm.trans ?_)
    unfold two
    generalize hf = f
    lib_ring
  rw [e, e (ratR.add (ratR.mul (tr S (cmp S k k)) (tr S (cmp S h h))) (ratR.neg (tr S (Ct S k h))))]
  refine ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ hfn q) (R2aAbs.leq ratR ratO _ _ ?_)
  generalize TimeDecay.pw hf (j + 1) = a
  generalize TimeDecay.pw _ (j + 1) = b
  generalize tr S (sqk S V' (j + 1)) = d
  lib_ring

end

/-! ## powers of one kernel -/

section
variable (S : Nat) (V : MP) (hV : Sy S V)
include hV

theorem ct_kp (a b : Nat) : VE S (Ct S (kp S V a) (kp S V b)) (kp S V (a + b + 1 + (b + a + 1) + 1)) := fun x y hx hy ux uy =>
  (cmp_ext S _ _ _ _ (fun x y hx hy ux uy => (kp_add S V b a x y hx hy ux uy).symm) (fun x y hx hy ux uy => (kp_add S V a b x y hx hy ux uy).symm) x y hx hy ux uy).trans
    (kp_add S V (b + a + 1) (a + b + 1) x y hx hy ux uy).symm

/-- **the insertion when 2b + 2 steps are added** -/
theorem kp_pow (A V' : MP) (hA : Sy S A) (hd : Dom S A V') (a b j : Nat) :
    ratO.le (pw (ratR.add (ratR.mul (tr S (cmp S A (kp S V (a + a + 1)))) (tr S (kp S V (b + b + 1)))) (ratR.neg (tr S (cmp S A (kp S V (a + b + 1 + (b + a + 1) + 1)))))) (j + 1))
      (ratR.mul (pw (ratR.add (ratR.mul (tr S (kp S V (a + a + 1))) (tr S (kp S V (b + b + 1)))) (ratR.neg (tr S (kp S V (a + b + 1 + (b + a + 1) + 1))))) (j + 1)) (tr S (sqk S V' (j + 1)))) := by
  rw [tr_ext S _ _ (cmp_ext S _ _ _ _ (ve_refl S A) (kp_add S V a a)), tr_ext S _ _ (kp_add S V a a), tr_ext S _ _ (kp_add S V b b),
    ← tr_ext S _ _ (cmp_ext S _ _ _ _ (ve_refl S A) (ct_kp S V hV a b)), ← tr_ext S _ _ (ct_kp S V hV a b)]
  exact wedge_pow S (kp S V a) (kp S V b) (kp_sym S V hV a) (kp_sym S V hV b) A V' hA hd j

end

end WedgeForm

#print axioms WedgeForm.rot
#print axioms WedgeForm.inner
#print axioms WedgeForm.ip_wedge
#print axioms WedgeForm.m2_wedge
#print axioms WedgeForm.wedge_pow
#print axioms WedgeForm.kp_pow
