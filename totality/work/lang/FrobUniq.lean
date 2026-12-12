/-
  lang/FrobUniq — uniqueness of Frobenius in Gal(ℚ(i)/ℚ) at primes 𝔓 ∤ 2 (P1d3b): id and conj cannot both be
  Frobenius elements at 𝔓 = (p, H) with p ≥ 3. Otherwise y − y^N ≡ 0 and −y − y^N ≡ 0, so 2y ≡ 0, 2y² ≡ 0, and
  with y² + 1 ≡ 0 (H | y² + 1 mod p) the constant 2 ≡ H W (mod p), so p | 2 (ConstMod.const_mod).
    zmp_lin, zmp_mulr, zmp_of_dvd   ZeroModP p H is closed under ℤ-linear combinations, multiplication, and
                                    contains the polynomials H divides mod p
    c012, c002, c2                  coefficient identities 2y = y − (−y), 2y² = 2y · y, 2 = 2(y² + 1) − 2y²
    two_ndvd, three_le              p ≥ 3 does not divide 2; a prime p ∉ {2} is ≥ 3
    frob_unique                     not both Frob 𝔓 id and Frob 𝔓 conj
  Lean 4 core plus lang/ConstMod, lang/FrobI; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.ConstMod
import lang.FrobI

namespace FrobUniq

open NumField ZPDeg ZPDeg3 ZPRed ZPRed2 ZPMod GalFin NFQ AutI AutI2

theorem zmp_lin (p : Nat) (H : ZP) (a b : Int) (u v r : ZP) (hr : ∀ i, cf r i = a * cf u i + b * cf v i)
    (hu : ZeroModP p H u) (hv : ZeroModP p H v) : ZeroModP p H r :=
  match hu, hv with
  | ⟨wu, hu⟩, ⟨wv, hv⟩ => ⟨addZ (scZ a wu) (scZ b wv), fun i =>
      match hu i, hv i with
      | ⟨t1, h1⟩, ⟨t2, h2⟩ => ⟨a * t1 + b * t2, by
          have e : cf (mulZ H (addZ (scZ a wu) (scZ b wv))) i = a * cf (mulZ H wu) i + b * cf (mulZ H wv) i := by
            rw [mul_comm_cf H (addZ (scZ a wu) (scZ b wv)) i, cf_mul_addZ H (scZ a wu) (scZ b wv) i,
              mul_sc_left a H wu i, mul_sc_left b H wv i, mul_comm_cf wu H i, mul_comm_cf wv H i]
          rw [hr i, e, (by lib_int : a * cf u i + b * cf v i - (a * cf (mulZ H wu) i + b * cf (mulZ H wv) i)
            = a * (cf u i - cf (mulZ H wu) i) + b * (cf v i - cf (mulZ H wv) i)), h1, h2]
          lib_int⟩⟩

theorem zmp_mulr (p : Nat) (H : ZP) (u z r : ZP) (hr : ∀ i, cf r i = cf (mulZ u z) i)
    (hu : ZeroModP p H u) : ZeroModP p H r :=
  match hu with
  | ⟨w, hw⟩ => ⟨mulZ w z, fun i =>
      match peqmod_mul (Int.ofNat p) z u (mulZ H w) hw i with
      | ⟨t, ht⟩ => ⟨t, by rw [hr i, ← mul_assoc_cf z H w i]; exact ht⟩⟩

theorem zmp_of_dvd (p : Nat) (H f : ZP) (h : DvdMod p H f) : ZeroModP p H f :=
  match h with
  | ⟨q, hq⟩ => ⟨q, fun i =>
      match hq i with
      | ⟨t, ht⟩ => ⟨-t, by
          rw [(by lib_int : cf f i - cf (mulZ H q) i = -(cf (mulZ H q) i - cf f i)), ht]
          lib_int⟩⟩

theorem c012 : ∀ i, cf [0, 2] i = cf [0, 1] i - cf [0, -1] i
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    show cf [] i = cf [] i - cf [] i
    rw [cf_nil]; lib_int

theorem c002 : ∀ i, cf [0, 0, 2] i = cf (mulZ [0, 2] [0, 1]) i
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem c2 : ∀ i, cf [2] i = 2 * cf fI i + -1 * cf [0, 0, 2] i
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | i + 3 => by
    show cf [] (i + 2) = 2 * cf [] i + -1 * cf [] i
    exact (cf_nil (i + 2)).trans ((by lib_int : (0 : Int) = 2 * 0 + -1 * 0).trans (by rw [cf_nil i]))

/-- p ≥ 3 does not divide 2. -/
theorem two_ndvd (p : Nat) (h3 : 3 ≤ p) (t : Int) (h : (2 : Int) = Int.ofNat p * t) : False :=
  match le_ex h3 with
  | ⟨q, hq⟩ => by
    rw [hq] at h
    cases t with
    | ofNat n =>
      cases n with
      | zero =>
        have h' : Int.ofNat 2 = Int.ofNat 0 := h
        exact Nat.noConfusion (Int.ofNat.inj h')
      | succ n =>
        have h' : Int.ofNat 2 = Int.ofNat ((q + 3) * (n + 1)) := h
        have e2 : 0 + 1 + 1 = ((q + 3) * n + q + 1) + 1 + 1 := (Int.ofNat.inj h').trans (by lib_nat)
        exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e2))
    | negSucc n =>
      have h' : Int.ofNat 2 = Int.negSucc ((q + 3) * n + (q + 2)) := h
      exact Int.noConfusion h'

/-- a prime p ∉ {2} is ≥ 3. -/
theorem three_le (p : Nat) (h2 : 2 ≤ p) (hne : p ∈ [2] → False) : 3 ≤ p :=
  match le_ex h2 with
  | ⟨0, hd⟩ => absurd (by rw [hd, zadd]; exact List.Mem.head _) hne
  | ⟨d + 1, hd⟩ => by rw [hd]; exact le_add d 3

/-- **id and conj are not both Frobenius elements at 𝔓 when p ≥ 3**. -/
theorem frob_unique (v : Place nfQ) (Pa : PrimeAbove nfQ nfI embQI v) (h3 : 3 ≤ v.p)
    (hid : Frob Pa idI) (hcj : Frob Pa conjI) : False := by
  have r1 : ZeroModP v.p Pa.P.g [0, 2] := zmp_lin v.p Pa.P.g 1 (-1) _ _ [0, 2] (fun i => by
      show cf [0, 2] i = 1 * cf (addZ [0, 1] (negZ (scZ 1 (powZ [0, 1] (normP v))))) i
        + -1 * cf (addZ [0, -1] (negZ (scZ 1 (powZ [0, 1] (normP v))))) i
      rw [cf_addZ, cf_addZ, cf_negZ, c012]
      lib_int) hid.2 hcj.2
  have r2 : ZeroModP v.p Pa.P.g [0, 0, 2] := zmp_mulr v.p Pa.P.g [0, 2] [0, 1] [0, 0, 2] c002 r1
  have hd : DvdMod v.p Pa.P.g fI := by rw [← Pa.samep]; exact Pa.P.dvd
  have r3 : ZeroModP v.p Pa.P.g [2] :=
    zmp_lin v.p Pa.P.g 2 (-1) fI [0, 0, 2] [2] c2 (zmp_of_dvd v.p Pa.P.g fI hd) r2
  match r3, le_ex Pa.P.irr.2.1 with
  | ⟨W, hW⟩, ⟨n, hn⟩ =>
    match ConstMod.const_mod (Int.ofNat v.p) Pa.P.g Pa.P.irr.1 n hn 2 W hW with
    | ⟨t, ht⟩ => exact two_ndvd v.p h3 t ht

end FrobUniq

#print axioms FrobUniq.zmp_lin
#print axioms FrobUniq.zmp_mulr
#print axioms FrobUniq.zmp_of_dvd
#print axioms FrobUniq.c012
#print axioms FrobUniq.c002
#print axioms FrobUniq.c2
#print axioms FrobUniq.two_ndvd
#print axioms FrobUniq.three_le
#print axioms FrobUniq.frob_unique
