/-
  lang/Euc5F2 — T49 (ℓ = 5, symbols step 12, u4): **primary primes above p ≡ 4 (mod 5) have real square**.
  If the irreducible π divides p then π | π^p and π | p, so π | cj π (lang/Euc5Frob: x^p ≡ cj x mod p):
  cj π = π ε with N ε = 1. If π is primary and λ ∤ π, then ε is primary (lang/Euc5DCj: ev_D(cj π) = (A, −0)),
  hence real (lang/Euc5PUnit.prim_real), and π = cj(cj π) = π ε² gives ε² = 1; so cj(π²) = π², and
  lang/Euc5Sq applies to π.
    C5, dvd_add, dvd_neg, dvd_mulr, dvd_pw, scal, frob_eq, dvd_cj, nq_cj, cj_cj, cancel, zp4_ne, sq_of_dvd, f2_sq
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Euc5Frob
import lang.Euc5DCj
import lang.Euc5Rat
import lang.IntCancel
import lib.RingTac
import lib.IntRing

namespace Euc5F2

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open Euc5Ev Euc5Cj Euc5PUnit
open Euc5Form Euc5Bal Euc5Gcd Euc5Fact Euc5Rat

theorem dvd_add (π a b : Int × Int × Int × Int) (ha : Dvd' π a) (hb : Dvd' π b) :
    Dvd' π ((Cyclo5.cyc5 LibInt.intR).add a b) :=
  match ha, hb with
  | ⟨c, hc⟩, ⟨d, hd⟩ => ⟨(Cyclo5.cyc5 LibInt.intR).add c d, by rw [hc, hd]; lib_ring⟩

theorem dvd_neg (π a : Int × Int × Int × Int) (ha : Dvd' π a) : Dvd' π ((Cyclo5.cyc5 LibInt.intR).neg a) :=
  match ha with
  | ⟨c, hc⟩ => ⟨(Cyclo5.cyc5 LibInt.intR).neg c, by rw [hc]; lib_ring⟩

theorem dvd_mulr (π a b : Int × Int × Int × Int) (ha : Dvd' π a) : Dvd' π ((Cyclo5.cyc5 LibInt.intR).mul a b) :=
  match ha with
  | ⟨c, hc⟩ => ⟨(Cyclo5.cyc5 LibInt.intR).mul c b, by rw [hc]; lib_ring⟩

theorem dvd_pw (π : Int × Int × Int × Int) (n : Nat) : Dvd' π (pw (Cyclo5.cyc5 LibInt.intR) π (n + 1)) :=
  ⟨pw (Cyclo5.cyc5 LibInt.intR) π n, by
    show (Cyclo5.cyc5 LibInt.intR).mul (pw (Cyclo5.cyc5 LibInt.intR) π n) π = _
    lib_ring⟩

theorem scal (k : Int) : ∀ w : Int × Int × Int × Int,
    (Cyclo5.cyc5 LibInt.intR).mul (zI k) w = (k * w.1, k * w.2.1, k * w.2.2.1, k * w.2.2.2)
  | (w0, w1, w2, w3) => by
    show (((k * w0) + (-(((0 * w3) + (0 * w2)) + (0 * w1)))) + ((0 * w3) + (0 * w2)),
      (((k * w1) + (0 * w0)) + (-(((0 * w3) + (0 * w2)) + (0 * w1)))) + (0 * w3),
      (((k * w2) + (0 * w1)) + (0 * w0)) + (-(((0 * w3) + (0 * w2)) + (0 * w1))),
      ((((k * w3) + (0 * w2)) + (0 * w1)) + (0 * w0)) + (-(((0 * w3) + (0 * w2)) + (0 * w1)))) = (k * w0, k * w1, k * w2, k * w3)
    exact Euc5Norm.tup4 (by lib_int) (by lib_int) (by lib_int) (by lib_int)

theorem fix1 (y c p e : Int) (h : y + -c = p * e) : y = c + p * e := by
  calc y = (y + -c) + c := by lib_int
    _ = p * e + c := by rw [h]
    _ = c + p * e := by lib_int

/-- **x^p = cj x + p·w** for p ≡ 4 (mod 5). -/
theorem frob_eq (j k : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hp4 : j + 1 + 1 = 5 * k + 4)
    (x : Int × Int × Int × Int) : ∃ w, pw (Cyclo5.cyc5 LibInt.intR) x (j + 1 + 1)
      = (Cyclo5.cyc5 LibInt.intR).add (cj x) ((Cyclo5.cyc5 LibInt.intR).mul (zI (Int.ofNat (j + 1 + 1))) w) :=
  match Euc5Frob.frob4_dvd j k hpr hp4 x with
  | ⟨⟨c0, e0⟩, ⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3, e3⟩⟩ => ⟨(c0, c1, c2, c3), by
      rw [scal]
      exact Prod.ext (fix1 _ _ _ _ e0) (Prod.ext (fix1 _ _ _ _ e1) (Prod.ext (fix1 _ _ _ _ e2) (fix1 _ _ _ _ e3)))⟩

/-- **π | p ⇒ π | cj π** (p ≡ 4 mod 5). -/
theorem dvd_cj (j k : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hp4 : j + 1 + 1 = 5 * k + 4)
    (π : Int × Int × Int × Int) (hdp : Dvd' π (zI (Int.ofNat (j + 1 + 1)))) : Dvd' π (cj π) :=
  match frob_eq j k hpr hp4 π with
  | ⟨w, hw⟩ => by
    have e : cj π = (Cyclo5.cyc5 LibInt.intR).add (pw (Cyclo5.cyc5 LibInt.intR) π (j + 1 + 1))
        ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul (zI (Int.ofNat (j + 1 + 1))) w)) := by
      rw [hw]; lib_ring
    rw [e]
    exact dvd_add _ _ _ (dvd_pw π (j + 1)) (dvd_neg _ _ (dvd_mulr _ _ _ hdp))

theorem nq_cj : ∀ x : Int × Int × Int × Int, Nq (cj x) = Nq x
  | (a, b, c, d) => by
    show N5 (a + -b) (-b) (d + -b) (c + -b) = N5 a b c d
    unfold N5
    lib_int

theorem cj_cj : ∀ x : Int × Int × Int × Int, cj (cj x) = x
  | (a, b, c, d) => by
    show (((a + -b) + -(-b)), -(-b), ((c + -b) + -(-b)), ((d + -b) + -(-b))) = (a, b, c, d)
    exact Euc5Norm.tup4 (by lib_int) (by lib_int) (by lib_int) (by lib_int)

/-- **cancellation by a nonzero element.** -/
theorem cancel (π a b : Int × Int × Int × Int) (hπ : Nq π ≠ 0)
    (h : (Cyclo5.cyc5 LibInt.intR).mul π a = (Cyclo5.cyc5 LibInt.intR).mul π b) : a = b := by
  have h0 : (Cyclo5.cyc5 LibInt.intR).mul π ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg b))
      = (Cyclo5.cyc5 LibInt.intR).zero := by
    calc _ = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).mul π a)
          ((Cyclo5.cyc5 LibInt.intR).neg ((Cyclo5.cyc5 LibInt.intR).mul π b)) := by lib_ring
      _ = _ := by rw [h]; lib_ring
  have hN := congrArg Nq h0
  rw [Euc5Box.nq_mul] at hN
  have hz : Nq ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg b)) = 0 :=
    match LibInt.int_noZD (Nq π) (Nq ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg b))) hN with
    | Or.inl h1 => absurd h1 hπ
    | Or.inr h2 => h2
  have hd : (Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg b) = (Cyclo5.cyc5 LibInt.intR).zero :=
    nrm_zero _ ((congrArg Int.natAbs hz).trans rfl)
  calc a = (Cyclo5.cyc5 LibInt.intR).add ((Cyclo5.cyc5 LibInt.intR).add a ((Cyclo5.cyc5 LibInt.intR).neg b)) b := by lib_ring
    _ = b := by rw [hd]; lib_ring

theorem zp4_ne (a e : Zp 4) (ha : a ≠ (ring 4).zero) (h : (ring 4).mul a e = (ring 4).zero) : e = (ring 4).zero :=
  match decEq e (ring 4).zero with
  | isTrue he => he
  | isFalse he => absurd h (nz_mul a e ha he)

/-- **π | cj π, π primary irreducible with λ ∤ π ⇒ cj(π²) = π².** -/
theorem sq_of_dvd (π : Int × Int × Int × Int) (hI : Irr π) (hdc : Dvd' π (cj π))
    (hP : PrimAlpha1.Prim 3 (lift π)) (hlam : (evD π).1 ≠ (ring 4).zero) :
    cj ((Cyclo5.cyc5 LibInt.intR).mul π π) = (Cyclo5.cyc5 LibInt.intR).mul π π := by
  have hπ : Nq π ≠ 0 := match hI.1 with
    | ⟨M, hM⟩ => fun h0 => Int.noConfusion (hM.symm.trans h0 : Int.ofNat (M + 2) = Int.ofNat 0) (fun h' => Nat.noConfusion h')
  match hdc with
  | ⟨ε, he⟩ =>
    have hNε : Nq ε = 1 := by
      have h1 := congrArg Nq he
      rw [nq_cj, Euc5Box.nq_mul] at h1
      exact IntCancel.int_cancel (Nq π) _ _ hπ (by rw [← h1]; lib_int)
    have hP' : PrimAlpha1.Prim 3 (lift π) := hP
    have h2 : (evD π).2 = (ring 4).zero := by
      have h := hP'
      have h' : (CycEis.phz (PrimAlpha1.D 3) 4 (PrimAlpha1.z 3) (lift π)).2 = (ring 4).zero := h
      rw [phz_lift (PrimAlpha1.D 3) (PrimAlpha1.z 3) Euc5Prim.phi_D] at h'
      exact h'
    have hε2 : (evD ε).2 = (ring 4).zero := by
      have h3 := congrArg evD he
      rw [Euc5DCj.evD_cj, evD_mul] at h3
      have h6 : (ring 4).neg (evD π).2
          = (ring 4).add ((ring 4).mul (evD π).1 (evD ε).2) ((ring 4).mul (evD π).2 (evD ε).1) := congrArg Prod.snd h3
      rw [h2] at h6
      have h4 : (ring 4).mul (evD π).1 (evD ε).2 = (ring 4).zero := by
        calc (ring 4).mul (evD π).1 (evD ε).2
            = (ring 4).add ((ring 4).add ((ring 4).mul (evD π).1 (evD ε).2) ((ring 4).mul (ring 4).zero (evD ε).1))
                ((ring 4).neg ((ring 4).mul (ring 4).zero (evD ε).1)) := by lib_ring
          _ = (ring 4).add ((ring 4).neg (ring 4).zero) ((ring 4).neg ((ring 4).mul (ring 4).zero (evD ε).1)) := by rw [h6]
          _ = (ring 4).zero := by lib_ring
      exact zp4_ne _ _ hlam h4
    have hPε : PrimAlpha1.Prim 3 (lift ε) := Euc5Prim.prim_of ε hε2
    have hrε : cj ε = ε := prim_real ε hNε hPε
    have hεε : (Cyclo5.cyc5 LibInt.intR).mul ε ε = (Cyclo5.cyc5 LibInt.intR).one := by
      apply cancel π _ _ hπ
      calc (Cyclo5.cyc5 LibInt.intR).mul π ((Cyclo5.cyc5 LibInt.intR).mul ε ε)
          = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul π ε) ε := by lib_ring
        _ = (Cyclo5.cyc5 LibInt.intR).mul (cj π) (cj ε) := by rw [← he, hrε]
        _ = cj (cj π) := (cj_mul _ _).symm.trans (by rw [← he])
        _ = π := cj_cj π
        _ = (Cyclo5.cyc5 LibInt.intR).mul π (Cyclo5.cyc5 LibInt.intR).one := by lib_ring
    rw [cj_mul, he]
    calc (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul π ε) ((Cyclo5.cyc5 LibInt.intR).mul π ε)
        = (Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul π π) ((Cyclo5.cyc5 LibInt.intR).mul ε ε) := by lib_ring
      _ = (Cyclo5.cyc5 LibInt.intR).mul π π := by rw [hεε]; lib_ring

/-- **u4 (f = 2): a primary prime π above p ≡ 4 (mod 5), λ ∤ π, has cj(π²) = π².** -/
theorem f2_sq (j k : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hp4 : j + 1 + 1 = 5 * k + 4)
    (π : Int × Int × Int × Int) (hI : Irr π) (hdp : Dvd' π (zI (Int.ofNat (j + 1 + 1))))
    (hP : PrimAlpha1.Prim 3 (lift π)) (hlam : (evD π).1 ≠ (ring 4).zero) :
    cj ((Cyclo5.cyc5 LibInt.intR).mul π π) = (Cyclo5.cyc5 LibInt.intR).mul π π :=
  sq_of_dvd π hI (dvd_cj j k hpr hp4 π hdp) hP hlam

end Euc5F2

#print axioms Euc5F2.dvd_add
#print axioms Euc5F2.dvd_neg
#print axioms Euc5F2.dvd_mulr
#print axioms Euc5F2.dvd_pw
#print axioms Euc5F2.scal
#print axioms Euc5F2.fix1
#print axioms Euc5F2.frob_eq
#print axioms Euc5F2.dvd_cj
#print axioms Euc5F2.nq_cj
#print axioms Euc5F2.cj_cj
#print axioms Euc5F2.cancel
#print axioms Euc5F2.zp4_ne
#print axioms Euc5F2.sq_of_dvd
#print axioms Euc5F2.f2_sq
