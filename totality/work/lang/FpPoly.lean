/-
  lang/FpPoly — ℤ[y]/(p) as a commutative ring of characteristic p, and the Frobenius congruence
  (a + b)^p ≡ a^p + b^p (mod p) in ℤ[y] (P1j tool J1). The canonical representative of x ∈ ℤ[y] reduces every
  coefficient to {0, …, p − 1} (IrrEx.redI); QuotRing then gives the ring, Frobenius.frob_add the congruence.
    redL, cf_redL, ex_quot      coefficientwise reduction; x = red x + p q
    small_eq, red_congr         c ≡ c' (mod p) ⇒ redI c = redI c'
    cf_mulc                     the coefficients of W · p
    dP                          the QData (F = p, pr = red)
    cst_addF, nsm_cst, nsm_mk, char_p   p · 1 = 0 in ℤ[y]/(p)
    cong_of_mk                  mk x = mk y ⇒ x = y + Q p
    frobP                       (a + b)^p = a^p + b^p + Q p in ℤ[y]
  Lean 4 core plus lang/QuotRing, lang/IrrEx, lang/QdAut; proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.QuotRing
import lang.IrrEx
import lang.QdAut

namespace FpPoly

open NumField ZPDeg ZPRing PDiv CycAut FTAChain

/-- coefficientwise reduction mod p = m + 2. -/
def redL (m : Nat) : ZP → ZP := List.map (fun c => Int.ofNat (IrrEx.redI m c))

theorem cf_redL (m : Nat) : ∀ (l : ZP) (i : Nat), cf (redL m l) i = Int.ofNat (IrrEx.redI m (cf l i))
  | [], i => by
    show cf [] i = Int.ofNat (IrrEx.redI m (cf [] i))
    (rw [cf_nil, IrrEx.red_of_dvd m 0 0 (by lib_int)]) <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => cf_redL m l i

/-- x = red x + p q coefficientwise. -/
theorem ex_quot (m : Nat) : ∀ l : ZP, Exists fun q : ZP => ∀ i, cf l i = cf (redL m l) i + (Int.ofNat (m + 1 + 1)) * cf q i
  | [] => ⟨[], fun i => by
      show cf [] i = cf [] i + (Int.ofNat (m + 1 + 1)) * cf [] i
      (rw [cf_nil]) <;> lib_int⟩
  | c :: l => match IrrEx.redI_spec m c, ex_quot m l with
    | ⟨t, ht⟩, ⟨q, hq⟩ => ⟨t :: q, fun i => match i with
      | 0 => by
        show c = Int.ofNat (IrrEx.redI m c) + (Int.ofNat (m + 1 + 1)) * t
        (rw [← ht]) <;> lib_int
      | i + 1 => hq i⟩

theorem lt_absurd (r r' P k : Nat) (hr : r < P) (h : r = r' + P * (k + 1)) : False :=
  Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr (by
    rw [h, (by lib_nat : r' + P * (k + 1) = (r' + P * k) + P)]
    exact Nat.le_add_left P _))

/-- two residues < P that differ by a multiple of P are equal. -/
theorem small_eq (r r' P : Nat) (hr : r < P) (hr' : r' < P) (k : Int)
    (h : Int.ofNat r = Int.ofNat r' + Int.ofNat P * k) : r = r' :=
  match k, h with
  | Int.ofNat 0, h => Int.ofNat.inj h
  | Int.ofNat (j + 1), h => (lt_absurd r r' P j hr (Int.ofNat.inj h)).elim
  | Int.negSucc j, h =>
    have h2 : Int.ofNat r' = Int.ofNat r + Int.ofNat P * Int.ofNat (j + 1) := by
      show Int.ofNat r' = Int.ofNat r + Int.ofNat P * (Int.ofNat j + 1)
      (rw [h, IrrEx.negS j]) <;> lib_int
    (lt_absurd r' r P j hr' (Int.ofNat.inj h2)).elim

/-- **c ≡ c' (mod p) ⇒ redI c = redI c'**. -/
theorem red_congr (m : Nat) (c c' t : Int) (h : c = c' + (Int.ofNat (m + 1 + 1)) * t) : IrrEx.redI m c = IrrEx.redI m c' :=
  match IrrEx.redI_spec m c, IrrEx.redI_spec m c' with
  | ⟨t1, h1⟩, ⟨t2, h2⟩ => small_eq _ _ _ (IrrEx.redI_lt m c) (IrrEx.redI_lt m c') (t + t2 - t1) (by
      rw [(by lib_int : Int.ofNat (IrrEx.redI m c) = c - (c - Int.ofNat (IrrEx.redI m c))), h1, h,
        (by lib_int : Int.ofNat (IrrEx.redI m c') = c' - (c' - Int.ofNat (IrrEx.redI m c'))), h2]
      lib_int)

/-- the coefficients of W · c. -/
theorem cf_mulc (W : T) (c : Int) (i : Nat) : cf (polyR.mul W (cst c)).1 i = c * cf W.1 i :=
  (congrArg (fun X : T => cf X.1 i) (show polyR.mul W (cst c) = polyR.mul (cst c) W by lib_ring)).trans (by
    show cf (ZPRing.mul (nz [c]) W).1 i = _
    rw [cfM, mul_congr_l W.1 (nz [c]).1 [c] (cf_nz [c]) i, CompY1.cf_c])

theorem cfAddT (a b : T) (i : Nat) : cf (polyR.add a b).1 i = cf a.1 i + cf b.1 i := cfA a b i

theorem P1' (m : Nat) (x : T) : Exists fun Q : T => x = polyR.add (nz (redL m x.1)) (polyR.mul Q (cst (Int.ofNat (m + 1 + 1)))) :=
  match ex_quot m x.1 with
  | ⟨q, hq⟩ => ⟨nz q, eqT _ _ fun i =>
      (hq i).trans (by
        (rw [cfAddT, cf_mulc, cf_nz, cf_nz]) <;> lib_int)⟩

theorem P2' (m : Nat) (x y W : T) (h : x = polyR.add y (polyR.mul W (cst (Int.ofNat (m + 1 + 1))))) :
    nz (redL m x.1) = nz (redL m y.1) :=
  nz_peq _ _ fun i => by
    rw [cf_redL, cf_redL, red_congr m (cf x.1 i) (cf y.1 i) (cf W.1 i) ((congrArg (fun X : T => cf X.1 i) h).trans
      (by
        show cf (polyR.add y (polyR.mul W (cst (Int.ofNat (m + 1 + 1))))).1 i = _
        (rw [cfAddT, cf_mulc]) <;> lib_int))]

/-- canonical representatives mod p. -/
def dP (m : Nat) : QuotRing.QData polyR where
  F := cst (Int.ofNat (m + 1 + 1))
  pr := fun x => nz (redL m x.1)
  P1 := P1' m
  P2 := P2' m

theorem cst_addF (a b : Int) : cst (a + b) = polyR.add (cst a) (cst b) := eqT _ _ fun i => by
  show cf (nz [a + b]).1 i = cf (ZPRing.add (nz [a]) (nz [b])).1 i
  rw [cfA, cf_nz, cf_nz, cf_nz]
  cases i with
  | zero => rfl
  | succ i =>
    show cf [] i = cf [] i + cf [] i
    rw [cf_nil]
    lib_int

theorem nsm_cst : ∀ n : Nat, Frobenius.nsm polyR n polyR.one = cst (Int.ofNat n)
  | 0 => rfl
  | n + 1 => by
    show polyR.add (Frobenius.nsm polyR n polyR.one) polyR.one = cst (Int.ofNat n + 1)
    (rw [nsm_cst n, cst_addF]) <;> rfl

theorem nsm_mk (m : Nat) : ∀ n : Nat, Frobenius.nsm (QuotRing.qring polyR (dP m)) n (QuotRing.qring polyR (dP m)).one
    = QuotRing.mk polyR (dP m) (Frobenius.nsm polyR n polyR.one)
  | 0 => rfl
  | n + 1 => by
    show (QuotRing.qring polyR (dP m)).add (Frobenius.nsm (QuotRing.qring polyR (dP m)) n (QuotRing.qring polyR (dP m)).one) (QuotRing.mk polyR (dP m) polyR.one)
      = QuotRing.mk polyR (dP m) (polyR.add (Frobenius.nsm polyR n polyR.one) polyR.one)
    rw [nsm_mk m n, QuotRing.mk_add]

/-- **p · 1 = 0 in ℤ[y]/(p)**. -/
theorem char_p (m : Nat) : Frobenius.nsm (QuotRing.qring polyR (dP m)) (m + 1 + 1) (QuotRing.qring polyR (dP m)).one
    = (QuotRing.qring polyR (dP m)).zero := by
  rw [nsm_mk, nsm_cst]
  exact QuotRing.mk_eq polyR (dP m) _ _ polyR.one (show cst (Int.ofNat (m + 1 + 1)) = polyR.add polyR.zero (polyR.mul polyR.one (cst (Int.ofNat (m + 1 + 1)))) by lib_ring)

/-- mk x = mk y ⇒ x = y + Q p. -/
theorem cong_of_mk (m : Nat) (x y : T) (h : QuotRing.mk polyR (dP m) x = QuotRing.mk polyR (dP m) y) :
    Exists fun Q : T => x = polyR.add y (polyR.mul Q (cst (Int.ofNat (m + 1 + 1)))) :=
  match (dP m).P1 x, (dP m).P1 y with
  | ⟨Q1, h1⟩, ⟨Q2, h2⟩ =>
    have e : (dP m).pr x = (dP m).pr y := congrArg Subtype.val h
    ⟨polyR.add Q1 (polyR.neg Q2),
      calc x = polyR.add ((dP m).pr x) (polyR.mul Q1 (dP m).F) := h1
        _ = polyR.add ((dP m).pr y) (polyR.mul Q1 (dP m).F) := by rw [e]
        _ = polyR.add (polyR.add ((dP m).pr y) (polyR.mul Q2 (dP m).F)) (polyR.mul (polyR.add Q1 (polyR.neg Q2)) (dP m).F) := by
          lib_ring
        _ = polyR.add y (polyR.mul (polyR.add Q1 (polyR.neg Q2)) (dP m).F) := by rw [← h2]⟩

/-- **(a + b)^p ≡ a^p + b^p (mod p) in ℤ[y]**. -/
theorem frobP (m : Nat) (hpr : ∀ d, Dv d (m + 1 + 1) → d = 1 ∨ d = m + 1 + 1) (a b : T) :
    Exists fun Q : T => Frobenius.pw polyR (polyR.add a b) (m + 1 + 1)
      = polyR.add (polyR.add (Frobenius.pw polyR a (m + 1 + 1)) (Frobenius.pw polyR b (m + 1 + 1)))
          (polyR.mul Q (cst (Int.ofNat (m + 1 + 1)))) :=
  cong_of_mk m _ _ (by
    rw [QuotRing.mk_pw, QuotRing.mk_add, QuotRing.mk_add, QuotRing.mk_pw, QuotRing.mk_pw]
    exact Frobenius.frob_add (QuotRing.qring polyR (dP m)) m hpr (char_p m) _ _)

end FpPoly

#print axioms FpPoly.redL
#print axioms FpPoly.cf_redL
#print axioms FpPoly.ex_quot
#print axioms FpPoly.lt_absurd
#print axioms FpPoly.small_eq
#print axioms FpPoly.red_congr
#print axioms FpPoly.cf_mulc
#print axioms FpPoly.cfAddT
#print axioms FpPoly.P1'
#print axioms FpPoly.P2'
#print axioms FpPoly.dP
#print axioms FpPoly.cst_addF
#print axioms FpPoly.nsm_cst
#print axioms FpPoly.nsm_mk
#print axioms FpPoly.char_p
#print axioms FpPoly.cong_of_mk
#print axioms FpPoly.frobP
