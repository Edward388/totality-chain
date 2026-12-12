/-
  lang/PlaceQ — places of ℚ = nfQ (P1d3c tool): the factor g of a place has degree 1, its constant term is ≡ 0
  (mod p), and so every prime 𝔓 = (p, H) of ℚ(i) lies over v (DvdMod p H (hcomp g [] 1), the numerator g(0)).
    top_mod_s, all_mod_s   ConstMod with (H W)_i ≡ 0 only for i ≥ s, s ≤ deg H
    deg1                   degZ v.g = 1
    zmp_self, cf_g         H ≡ 0 mod (p, H); the coefficients of v.g are g₀, 1, 0, …
    g0_dvd                 p | g₀ = cf v.g 0
    one_pow, hcomp_nil     1^k = 1; hcompAux [] d e (i + 1) = []
    over_any               DvdMod v.p H (hcomp v.g embQI.e embQI.d) for every H
    above                  a place of ℚ(i) with the same p gives a PrimeAbove
  Lean 4 core plus lang/FrobUniq, lang/SplitI; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.FrobUniq
import lang.SplitI

namespace PlaceQ

open NumField ZPDeg ZPDeg2 ZPDeg3 ZPRed ZPRed2 ZPMod ConstMod GalFin NFQ AutI2 FrobUniq

theorem top_mod_s (m : Int) (H : ZP) (hH : Monic H) (n s : Nat) (hn : degZ H = n + s) (W : ZP)
    (hW : ∀ i, Exists fun t : Int => cf (mulZ W H) (i + s) = m * t)
    (L : Nat) (hv : VanMod m W L) : Exists fun t : Int => cf W L = m * t := by
  have tH := monic_top H hH
  have vanW' : VanAbove (W.take (L + 1)) L := fun i => cf_take_high W (L + 1) i
  have tm := top_mul H (degZ H) tH.1 (W.take (L + 1)) L vanW'
  have c1 : cf (mulZ (W.take (L + 1)) H) (degZ H + L) = cf W L := by
    rw [tm.2, tH.2, cf_take_low W (L + 1) L (Nat.lt_succ_self L)]
    lib_int
  match peqmod_mul m H W (W.take (L + 1)) (take_congr m W L hv) (degZ H + L), hW (n + L) with
  | ⟨t1, h1⟩, ⟨t2, h2⟩ =>
    have e : degZ H + L = n + L + s := by rw [hn]; lib_nat
    rw [e] at h1 c1
    exact ⟨t2 - t1, by
      rw [← c1, (by lib_int : cf (mulZ (W.take (L + 1)) H) (n + L + s)
        = cf (mulZ W H) (n + L + s) - (cf (mulZ W H) (n + L + s) - cf (mulZ (W.take (L + 1)) H) (n + L + s))), h1, h2]
      lib_int⟩

theorem all_mod_s (m : Int) (H : ZP) (hH : Monic H) (n s : Nat) (hn : degZ H = n + s) (W : ZP)
    (hW : ∀ i, Exists fun t : Int => cf (mulZ W H) (i + s) = m * t) :
    ∀ L, VanMod m W L → ∀ i, Exists fun t : Int => cf W i = m * t
  | 0, hv, 0 => top_mod_s m H hH n s hn W hW 0 hv
  | 0, hv, i + 1 => hv i
  | L + 1, hv, i => all_mod_s m H hH n s hn W hW L (fun j => match j with
      | 0 => match top_mod_s m H hH n s hn W hW (L + 1) hv with
        | ⟨t, ht⟩ => ⟨t, by rw [zadd]; exact ht⟩
      | j + 1 => match hv j with
        | ⟨t, ht⟩ => ⟨t, by rw [(by lib_nat : j + 1 + (L + 1) = j + (L + 1 + 1))]; exact ht⟩) i

/-- **the factor of a place of ℚ has degree 1**. -/
theorem deg1 (v : Place nfQ) : degZ v.g = 1 :=
  match le_ex v.irr.2.1, v.dvd with
  | ⟨0, hd⟩, _ => hd.trans (zadd 1)
  | ⟨d + 1, hd⟩, ⟨q, hq⟩ => by
    have hW : ∀ i, Exists fun t : Int => cf (mulZ q v.g) (i + 2) = Int.ofNat v.p * t := fun i =>
      match hq (i + 2) with
      | ⟨t, ht⟩ => ⟨t, by
          have e : cf (mulZ v.g q) (i + 2) - cf [] i = Int.ofNat v.p * t := ht
          rw [cf_nil, mul_comm_cf v.g q] at e
          rw [(by lib_int : cf (mulZ q v.g) (i + 2) = cf (mulZ q v.g) (i + 2) - 0), e]⟩
    have hall := all_mod_s (Int.ofNat v.p) v.g v.irr.1 d 2 hd q hW q.length (van_len _ q)
    match mod_zero_mul (Int.ofNat v.p) v.g q hall 1, hq 1 with
    | ⟨t1, h1⟩, ⟨t2, h2⟩ =>
      have e : cf (mulZ v.g q) 1 - 1 = Int.ofNat v.p * t2 := h2
      rw [mul_comm_cf v.g q, h1] at e
      exact (SplitI.int_ndvd_one v.p v.prime.1 (t1 - t2) (by
        rw [(by lib_int : (1 : Int) - 0 = Int.ofNat v.p * t1 - (Int.ofNat v.p * t1 - 1)), e]
        lib_int)).elim

theorem cf_one_mul (H : ZP) (i : Nat) : cf (mulZ H [1]) i = cf H i := by
  rw [mul_comm_cf H [1] i]
  show cf (addZ (scZ 1 H) [0]) i = cf H i
  rw [cf_addZ, cf_scZ]
  cases i with
  | zero => show 1 * cf H 0 + 0 = cf H 0; lib_int
  | succ i => show 1 * cf H (i + 1) + cf [] i = cf H (i + 1); rw [cf_nil]; lib_int

theorem zmp_self (p : Nat) (H : ZP) : ZeroModP p H H :=
  ⟨[1], fun i => ⟨0, by rw [cf_one_mul]; lib_int⟩⟩

theorem cf_g (v : Place nfQ) : ∀ i, cf [cf v.g 0] i = 1 * cf v.g i + -1 * cf nfQ.f i
  | 0 => by show cf v.g 0 = 1 * cf v.g 0 + -1 * -0; lib_int
  | 1 => by
    have t := (monic_top v.g v.irr.1).2
    rw [deg1 v] at t
    show (0 : Int) = 1 * cf v.g 1 + -1 * 1
    rw [t]; lib_int
  | i + 2 => by
    have t := (monic_top v.g v.irr.1).1 i
    show cf [] (i + 1) = 1 * cf v.g (i + 2) + -1 * cf [] i
    have t' : cf v.g (i + (degZ v.g + 1)) = 0 := t
    rw [deg1 v] at t'
    have t2 : cf v.g (i + 2) = 0 := t'
    rw [cf_nil, cf_nil, t2]; lib_int

/-- **p divides the constant term of v.g**. -/
theorem g0_dvd (v : Place nfQ) : Exists fun t : Int => cf v.g 0 = Int.ofNat v.p * t :=
  match zmp_lin v.p v.g 1 (-1) v.g nfQ.f [cf v.g 0] (cf_g v) (zmp_self v.p v.g) (zmp_of_dvd v.p v.g nfQ.f v.dvd),
    le_ex v.irr.2.1 with
  | ⟨W, hW⟩, ⟨n, hn⟩ => ConstMod.const_mod (Int.ofNat v.p) v.g v.irr.1 n hn (cf v.g 0) W hW

theorem one_pow : ∀ k : Nat, (1 : Nat) ^ k = 1
  | 0 => rfl
  | k + 1 => (congrArg (fun x : Nat => x * 1) (one_pow k) : 1 ^ k * 1 = 1 * 1)

theorem hcomp_nil (d : Int) : ∀ (e : ZP) (i : Nat), hcompAux [] d e (i + 1) = []
  | [], _ => rfl
  | c :: e, i => (congrArg (addZ (scZ (c * d ^ e.length) [])) (hcomp_nil d e (i + 1))).trans rfl

/-- **every H divides the image of g(0) mod p**. -/
theorem over_any (v : Place nfQ) (H : ZP) : DvdMod v.p H (hcomp v.g embQI.e (Int.ofNat embQI.d)) :=
  match g0_dvd v with
  | ⟨t, ht⟩ => ⟨[], fun i => by
      cases hg : v.g with
      | nil =>
        exact ⟨0, by
          show cf (mulZ H []) i - cf (hcomp [] [] 1) i = Int.ofNat v.p * 0
          show cf (mulZ H []) i - cf [] i = _
          rw [mul_nil_right, cf_nil]; lib_int⟩
      | cons c e =>
        have hc : c = Int.ofNat v.p * t := by
          have h0 : cf v.g 0 = c := (congrArg (fun l => cf l 0) hg).trans rfl
          rw [← h0]; exact ht
        have hh : hcomp (c :: e) [] (Int.ofNat 1) = addZ (scZ (c * (Int.ofNat 1) ^ e.length) [1]) [] :=
          congrArg (addZ (scZ (c * (Int.ofNat 1) ^ e.length) [1])) (hcomp_nil (Int.ofNat 1) e 0)
        have hp1 : (Int.ofNat 1) ^ e.length = 1 := congrArg Int.ofNat (one_pow e.length)
        show Exists fun k : Int => cf (mulZ H []) i - cf (hcomp (c :: e) [] (Int.ofNat 1)) i = Int.ofNat v.p * k
        rw [hh, hp1, mul_nil_right, cf_addZ, cf_nil, cf_scZ]
        cases i with
        | zero => exact ⟨-t, by show (0 : Int) - (c * 1 * 1 + 0) = _; rw [hc]; lib_int⟩
        | succ i => exact ⟨0, by show (0 : Int) - (c * 1 * cf [] i + 0) = _; rw [cf_nil]; lib_int⟩⟩

/-- **a place of ℚ(i) with the same p lies over v**. -/
def above (v : Place nfQ) (P : Place nfI) (hp : P.p = v.p) : PrimeAbove nfQ nfI embQI v :=
  ⟨P, hp, over_any v P.g⟩

end PlaceQ

#print axioms PlaceQ.top_mod_s
#print axioms PlaceQ.all_mod_s
#print axioms PlaceQ.deg1
#print axioms PlaceQ.cf_one_mul
#print axioms PlaceQ.zmp_self
#print axioms PlaceQ.cf_g
#print axioms PlaceQ.g0_dvd
#print axioms PlaceQ.one_pow
#print axioms PlaceQ.hcomp_nil
#print axioms PlaceQ.over_any
#print axioms PlaceQ.above
