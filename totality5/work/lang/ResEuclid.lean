/-
  lang/ResEuclid — the extended Euclidean algorithm for polynomials over a field with a zero test and inverses
  (TowerExists step T1: Bezout pairs for the level-0 state of HenselFac / HenselDegSeq over F = 𝔽_ℓ[y]/(H̄)).
  Polynomials are coefficient lists (found/Mot57–58) and the identities hold in polRing (found/Mot60), i.e. as
  coefficient lists, not pointwise.
    FieldT         a commutative ring with a sound zero test and inv with inv a · a = 1 for a ≠ 0
    topNZ          strips trailing zeros: none (q is coefficient-zero) or some (b, c), q = b ++ [c], c ≠ 0
    topNZ_none, topNZ_some
    dv             division of p by q = b ++ [c] through the monic c⁻¹ q (lang/MonicDiv)
    div_eq         p = Q · (c⁻¹ · q) + rem, with rem.length = b.length < q.length
    xg n p q       (a, b, d) by n Euclid steps
    xg_bezout      a p + b q = d                              (every n)
    xg_dvd         q.length ≤ n  ⇒  d ∣ p and d ∣ q
    xg_gcd         every common divisor of p and q divides d (so d is a gcd)
    xg_unit        if d w = 1 then (a w) p + (b w) q = 1        (coprime case: the Bezout pair)
    const_unit     a nonzero constant [e] is a unit, with inverse [e⁻¹]
  Lean 4 core plus lang/HenselDeg (lib_ring); proofs by hand, no axioms.
-/
import lang.HenselDeg

namespace ResEuclid

open DetChain LibRing
open Found.Mot57 (coef Ext ext_symm ext_trans ext_refl)
open Found.Mot58 (addR scal mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq)
open HenselDeg (mk_add mk_mul mk_scal mk_cmul len_scal)

/-- a commutative ring with a sound zero test and inverses of the nonzero elements. -/
structure FieldT {R : Type} (K : CRing R) where
  Z : ZTest K
  inv : R → R
  inv_mul : ∀ a, Z.isZ a = false → K.mul (inv a) a = K.one

/-- the Bezout step as a ring identity: from p = Q M + r, M = C q and a' q + b' r = d. -/
theorem alg_step {S : Type} (P : CRing S) (p q Q M C r a' b' d : S)
    (h1 : p = P.add (P.mul Q M) r) (h2 : M = P.mul C q) (ih : P.add (P.mul a' q) (P.mul b' r) = d) :
    P.add (P.mul b' p) (P.mul (P.add a' (P.neg (P.mul b' (P.mul C Q)))) q) = d := by
  subst h1 h2 ih
  lib_ring

/-- the divisibility step: d ∣ q and d ∣ r give d ∣ p. -/
theorem dvd_alg {S : Type} (P : CRing S) (p q Q M C r d u v : S)
    (h1 : p = P.add (P.mul Q M) r) (h2 : M = P.mul C q) (hu : q = P.mul d u) (hv : r = P.mul d v) :
    p = P.mul d (P.add (P.mul Q (P.mul C u)) v) := by
  subst h1 h2 hu hv
  lib_ring

theorem base_alg {S : Type} (P : CRing S) (x y : S) : P.add (P.mul P.one x) (P.mul P.zero y) = x := by
  lib_ring

theorem base_dvd {S : Type} (P : CRing S) (x : S) : x = P.mul x P.one ∧ P.zero = P.mul x P.zero :=
  ⟨by lib_ring, by lib_ring⟩

theorem gcd_alg {S : Type} (P : CRing S) (p q a b d e s t : S)
    (hb : P.add (P.mul a p) (P.mul b q) = d) (hs : p = P.mul e s) (ht : q = P.mul e t) :
    d = P.mul e (P.add (P.mul a s) (P.mul b t)) := by
  subst hb hs ht
  lib_ring

theorem unit_alg {S : Type} (P : CRing S) (p q a b d w : S)
    (hb : P.add (P.mul a p) (P.mul b q) = d) (hw : P.mul d w = P.one) :
    P.add (P.mul (P.mul a w) p) (P.mul (P.mul b w) q) = P.one := by
  rw [← hw, ← hb]
  lib_ring

section
variable {R : Type} (K : CRing R) (F : FieldT K)

/-- the leading-coefficient decision for a lone coefficient. -/
def nzLead (a : R) : Bool → Option (List R × R)
  | true => none
  | false => some ([], a)

/-- one step of stripping from the top. -/
def topC (a : R) : Option (List R × R) → Option (List R × R)
  | some bc => some (a :: bc.1, bc.2)
  | none => nzLead a (F.Z.isZ a)

/-- none if q is coefficient-zero, else some (b, c) with q = b ++ [c] up to trailing zeros and c ≠ 0. -/
def topNZ : List R → Option (List R × R)
  | [] => none
  | a :: l => topC K F a (topNZ l)

theorem topNZ_none : ∀ q : List R, topNZ K F q = none → Ext K q []
  | [], _ => ext_refl K _
  | a :: l, h => by
    cases hl : topNZ K F l with
    | some bc =>
      have e : topNZ K F (a :: l) = some (a :: bc.1, bc.2) := by
        show topC K F a (topNZ K F l) = _
        rw [hl]
        rfl
      rw [e] at h
      exact nomatch h
    | none =>
      cases ha : F.Z.isZ a with
      | false =>
        have e : topNZ K F (a :: l) = some ([], a) := by
          show topC K F a (topNZ K F l) = _
          rw [hl]
          show nzLead a (F.Z.isZ a) = _
          rw [ha]
          rfl
        rw [e] at h
        exact nomatch h
      | true =>
        exact fun i => match i with
          | 0 => F.Z.sound a ha
          | j + 1 => topNZ_none l hl j

theorem topNZ_some : ∀ (q : List R) (bc : List R × R), topNZ K F q = some bc →
    F.Z.isZ bc.2 = false ∧ Ext K q (bc.1 ++ [bc.2]) ∧ bc.1.length + 1 ≤ q.length
  | [], _, h => nomatch h
  | a :: l, bc, h => by
    cases hl : topNZ K F l with
    | some bc' =>
      have e : topNZ K F (a :: l) = some (a :: bc'.1, bc'.2) := by
        show topC K F a (topNZ K F l) = _
        rw [hl]
        rfl
      rw [e] at h
      have hb := Option.some.inj h
      subst hb
      have ih := topNZ_some l bc' hl
      exact ⟨ih.1, fun i => match i with
        | 0 => rfl
        | j + 1 => ih.2.1 j, Nat.succ_le_succ ih.2.2⟩
    | none =>
      cases ha : F.Z.isZ a with
      | true =>
        have e : topNZ K F (a :: l) = none := by
          show topC K F a (topNZ K F l) = _
          rw [hl]
          show nzLead a (F.Z.isZ a) = _
          rw [ha]
          rfl
        rw [e] at h
        exact nomatch h
      | false =>
        have e : topNZ K F (a :: l) = some ([], a) := by
          show topC K F a (topNZ K F l) = _
          rw [hl]
          show nzLead a (F.Z.isZ a) = _
          rw [ha]
          rfl
        rw [e] at h
        have hb := Option.some.inj h
        subst hb
        exact ⟨ha, fun i => match i with
          | 0 => rfl
          | j + 1 => topNZ_none K F l hl j, Nat.succ_le_succ (Nat.zero_le _)⟩

/-- the monic normalisation: a⁻¹ b ++ [1] is a⁻¹ (b ++ [c]) when a c = 1. -/
theorem scal_top (a c : R) (h : K.mul a c = K.one) :
    ∀ b : List R, Ext K (scal K a b ++ [K.one]) (scal K a (b ++ [c]))
  | [] => fun i => match i with
    | 0 => h.symm
    | _ + 1 => rfl
  | _ :: b => fun i => match i with
    | 0 => rfl
    | j + 1 => scal_top a c h b j

/-- division of p by b ++ [c] through the monic c⁻¹ (b ++ [c]). -/
def dv (bc : List R × R) (p : List R) : List R × List R :=
  MonicDiv.divM K (scal K (F.inv bc.2) bc.1) p

/-- **division with remainder** over the field: p = Q · (c⁻¹ q) + rem, rem.length = b.length. -/
theorem div_eq (q : List R) (bc : List R × R) (h : topNZ K F q = some bc) (p : List R) :
    mk K F.Z p = (polRing K F.Z).add
      ((polRing K F.Z).mul (mk K F.Z (dv K F bc p).1) (mk K F.Z (scal K (F.inv bc.2) bc.1 ++ [K.one])))
      (mk K F.Z (dv K F bc p).2) ∧
    mk K F.Z (scal K (F.inv bc.2) bc.1 ++ [K.one]) = (polRing K F.Z).mul (mk K F.Z [F.inv bc.2]) (mk K F.Z q) ∧
    (dv K F bc p).2.length = bc.1.length := by
  have hs := topNZ_some K F q bc h
  refine ⟨?_, ?_, ?_⟩
  · rw [← mk_mul, ← mk_add]
    exact mk_eq K F.Z _ _ (MonicDiv.divM_ext K _ p)
  · rw [mk_eq K F.Z _ _ (scal_top K (F.inv bc.2) bc.2 (F.inv_mul bc.2 hs.1) bc.1), mk_scal,
      mk_eq K F.Z _ _ (ext_symm K _ _ hs.2.1)]
  · exact (MonicDiv.divM_len K _ p).trans (len_scal K _ _)

/-- the triple (a, b, d). -/
abbrev Tr := PolT K F.Z × PolT K F.Z × PolT K F.Z

/-- one Euclid step, given the recursive call. -/
def xgS (p q : List R) (rec : List R → List R → Tr K F) : Option (List R × R) → Tr K F
  | none => ((polRing K F.Z).one, (polRing K F.Z).zero, mk K F.Z p)
  | some bc => ((rec q (dv K F bc p).2).2.1,
      (polRing K F.Z).add (rec q (dv K F bc p).2).1 ((polRing K F.Z).neg ((polRing K F.Z).mul
        (rec q (dv K F bc p).2).2.1 ((polRing K F.Z).mul (mk K F.Z [F.inv bc.2]) (mk K F.Z (dv K F bc p).1)))),
      (rec q (dv K F bc p).2).2.2)

/-- n steps of the extended Euclidean algorithm. -/
def xg : Nat → List R → List R → Tr K F
  | 0, p, _ => ((polRing K F.Z).one, (polRing K F.Z).zero, mk K F.Z p)
  | n + 1, p, q => xgS K F p q (xg n) (topNZ K F q)

/-- **Bezout**: a p + b q = d, for every number of steps. -/
theorem xg_bezout : ∀ (n : Nat) (p q : List R),
    (polRing K F.Z).add ((polRing K F.Z).mul (xg K F n p q).1 (mk K F.Z p))
      ((polRing K F.Z).mul (xg K F n p q).2.1 (mk K F.Z q)) = (xg K F n p q).2.2
  | 0, p, q => base_alg (polRing K F.Z) (mk K F.Z p) (mk K F.Z q)
  | n + 1, p, q => by
    have e : xg K F (n + 1) p q = xgS K F p q (xg K F n) (topNZ K F q) := rfl
    rw [e]
    cases h : topNZ K F q with
    | none => exact base_alg (polRing K F.Z) (mk K F.Z p) (mk K F.Z q)
    | some bc =>
      have hd := div_eq K F q bc h p
      exact alg_step (polRing K F.Z) (mk K F.Z p) (mk K F.Z q) (mk K F.Z (dv K F bc p).1) _
        (mk K F.Z [F.inv bc.2]) (mk K F.Z (dv K F bc p).2) _ _ _ hd.1 hd.2.1 (xg_bezout n q (dv K F bc p).2)

theorem mk_nil_ext (q : List R) (h : Ext K q []) : mk K F.Z q = (polRing K F.Z).zero :=
  mk_eq K F.Z q [] h

/-- **divisibility**: with enough steps, d divides p and q. -/
theorem xg_dvd : ∀ (n : Nat) (p q : List R), q.length ≤ n →
    Exists fun u : PolT K F.Z => Exists fun v : PolT K F.Z =>
      mk K F.Z p = (polRing K F.Z).mul (xg K F n p q).2.2 u ∧ mk K F.Z q = (polRing K F.Z).mul (xg K F n p q).2.2 v
  | 0, p, [], _ => ⟨_, _, (base_dvd (polRing K F.Z) (mk K F.Z p)).1,
      (mk_nil_ext K F [] (ext_refl K _)).trans (base_dvd (polRing K F.Z) (mk K F.Z p)).2⟩
  | 0, _, _ :: _, hl => absurd hl (Nat.not_succ_le_zero _)
  | n + 1, p, q, hl => by
    have e : xg K F (n + 1) p q = xgS K F p q (xg K F n) (topNZ K F q) := rfl
    rw [e]
    cases h : topNZ K F q with
    | none =>
      exact ⟨_, _, (base_dvd (polRing K F.Z) (mk K F.Z p)).1,
        (mk_nil_ext K F q (topNZ_none K F q h)).trans (base_dvd (polRing K F.Z) (mk K F.Z p)).2⟩
    | some bc =>
      have hd := div_eq K F q bc h p
      have hs := topNZ_some K F q bc h
      have hlen : (dv K F bc p).2.length ≤ n := by
        rw [hd.2.2]
        exact Nat.le_of_succ_le_succ (Nat.le_trans hs.2.2 hl)
      have ih := xg_dvd n q (dv K F bc p).2 hlen
      match ih with
      | ⟨u, v, hu, hv⟩ =>
        exact ⟨_, u, dvd_alg (polRing K F.Z) _ _ _ _ _ _ _ _ _ hd.1 hd.2.1 hu hv, hu⟩

/-- **d is a gcd**: every common divisor of p and q divides d. -/
theorem xg_gcd (n : Nat) (p q : List R) (e s t : PolT K F.Z)
    (hs : mk K F.Z p = (polRing K F.Z).mul e s) (ht : mk K F.Z q = (polRing K F.Z).mul e t) :
    (xg K F n p q).2.2 = (polRing K F.Z).mul e
      ((polRing K F.Z).add ((polRing K F.Z).mul (xg K F n p q).1 s) ((polRing K F.Z).mul (xg K F n p q).2.1 t)) :=
  gcd_alg (polRing K F.Z) _ _ _ _ _ e s t (xg_bezout K F n p q) hs ht

/-- **the Bezout pair in the coprime case**: if d w = 1 then (a w) p + (b w) q = 1. -/
theorem xg_unit (n : Nat) (p q : List R) (w : PolT K F.Z) (hw : (polRing K F.Z).mul (xg K F n p q).2.2 w = (polRing K F.Z).one) :
    (polRing K F.Z).add ((polRing K F.Z).mul ((polRing K F.Z).mul (xg K F n p q).1 w) (mk K F.Z p))
      ((polRing K F.Z).mul ((polRing K F.Z).mul (xg K F n p q).2.1 w) (mk K F.Z q)) = (polRing K F.Z).one :=
  unit_alg (polRing K F.Z) _ _ _ _ _ w (xg_bezout K F n p q) hw

/-- a nonzero constant is a unit. -/
theorem const_unit (e : R) (he : F.Z.isZ e = false) :
    (polRing K F.Z).mul (mk K F.Z [e]) (mk K F.Z [F.inv e]) = (polRing K F.Z).one := by
  rw [← mk_cmul, K.mul_comm]
  show mk K F.Z [K.mul (F.inv e) e] = mk K F.Z [K.one]
  rw [F.inv_mul e he]

end

end ResEuclid

#print axioms ResEuclid.alg_step
#print axioms ResEuclid.dvd_alg
#print axioms ResEuclid.base_alg
#print axioms ResEuclid.base_dvd
#print axioms ResEuclid.gcd_alg
#print axioms ResEuclid.unit_alg
#print axioms ResEuclid.topNZ_none
#print axioms ResEuclid.topNZ_some
#print axioms ResEuclid.scal_top
#print axioms ResEuclid.div_eq
#print axioms ResEuclid.xg_bezout
#print axioms ResEuclid.mk_nil_ext
#print axioms ResEuclid.xg_dvd
#print axioms ResEuclid.xg_gcd
#print axioms ResEuclid.xg_unit
#print axioms ResEuclid.const_unit
