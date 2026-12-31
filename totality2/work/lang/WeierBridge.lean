/-
  lang/WeierBridge — LGL Shimura step, piece E10 (general Weierstrass form to the form with a_1 = a_3 = 0), for the
  BSD trivial-torsor clause 3 of window 2. Over field data (lang/ChordGroup.FD) with an inverse i of 2, the curve
      E : y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6
  with the chord-tangent law wadd (chord slope (y_1 - y_2)/(x_1 - x_2); when x_1 = x_2 the sum is O if
  s = y_1 + y_2 + a_1 x_2 + a_3 vanishes, else the tangent slope (3x_1^2 + 2a_2 x_1 + a_4 - a_1 y_1)/s; third point
  x_3 = l^2 + a_1 l - a_2 - x_1 - x_2, y_3 = -(l + a_1) x_3 - (y_1 - l x_1) - a_3), and with h = a_1 i, k = a_3 i, the map
      phi (x, y) = (x, y + h x + k)
  sends E to E' : y^2 = x^3 + (a_2 + h^2) x^2 + (a_4 + 2hk) x + (a_6 + k^2) (on_phi, on_phi_inv), is injective
  (phi_inj) and carries wadd to the law padd of lang/ChordGroup (weier_bridge). Hence associativity of padd on E'
  gives associativity of wadd on E (weier_assoc). same_y: x_1 = x_2 and s invertible force y_1 = y_2.
    OnW, tnum, chordW, tanW, waddA, wadd, phi, ptA_eq, same_y, on_phi, on_phi_inv, phi_inj, bridge2, weier_bridge,
    weier_assoc
  Lean 4 core plus lang/ChordGroup, lang/ChordTwoTors; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup
import lang.ChordTwoTors

namespace WeierBridge

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup

section
variable {R : Type} (K : CRing R)

/-- the point lies on y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6. -/
def OnW (a1 a2 a3 a4 a6 : R) : Pt R → Prop
  | Pt.O => True
  | Pt.A x y => K.add (K.add (K.mul y y) (K.mul (K.mul a1 x) y)) (K.mul a3 y) = gc K a2 a4 a6 x

/-- numerator of the tangent slope, 3x^2 + 2a_2 x + a_4 - a_1 y. -/
def tnum (a1 a2 a4 x y : R) : R :=
  K.add (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul x x)) (K.mul (K.add a2 a2) x)) a4) (K.neg (K.mul a1 y))

/-- the third point from a slope l through (x_1, y_1) and x_2. -/
def thirdW (a1 a2 a3 l x1 y1 x2 : R) : Pt R :=
  Pt.A (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x1)) (K.neg x2))
    (K.add (K.add (K.neg (K.mul (K.add l a1) (K.add (K.add (K.add (K.add (K.mul l l) (K.mul a1 l)) (K.neg a2)) (K.neg x1)) (K.neg x2))))
      (K.neg (K.add y1 (K.neg (K.mul l x1))))) (K.neg a3))

def chordW (a1 a2 a3 x1 y1 x2 y2 d : R) : Pt R := thirdW K a1 a2 a3 (K.mul (K.add y1 (K.neg y2)) d) x1 y1 x2

def tanW (a1 a2 a3 a4 x1 y1 e : R) : Pt R := thirdW K a1 a2 a3 (K.mul (tnum K a1 a2 a4 x1 y1) e) x1 y1 x1

/-- the sum of two affine points of E. -/
def waddA (F : FD K) (a1 a2 a3 a4 x1 y1 x2 y2 : R) : Pt R :=
  match F.isz (K.add x1 (K.neg x2)) with
  | false => chordW K a1 a2 a3 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2)))
  | true =>
    match F.isz (K.add (K.add (K.add y1 y2) (K.mul a1 x2)) a3) with
    | true => Pt.O
    | false => tanW K a1 a2 a3 a4 x1 y1 (F.inv (K.add (K.add (K.add y1 y2) (K.mul a1 x2)) a3))

/-- the chord-tangent law of E. -/
def wadd (F : FD K) (a1 a2 a3 a4 : R) : Pt R → Pt R → Pt R
  | Pt.O, Q => Q
  | Pt.A x y, Pt.O => Pt.A x y
  | Pt.A x1 y1, Pt.A x2 y2 => waddA K F a1 a2 a3 a4 x1 y1 x2 y2

/-- (x, y) to (x, y + h x + k). -/
def phi (h k : R) : Pt R → Pt R
  | Pt.O => Pt.O
  | Pt.A x y => Pt.A x (K.add y (K.add (K.mul h x) k))

theorem ptA_eq (a b c d : R) (h1 : a = c) (h2 : b = d) : (Pt.A a b : Pt R) = Pt.A c d := by
  rw [h1, h2]

/-- two points of E with the same x and invertible s have the same y. -/
theorem same_y (a1 a2 a3 a4 a6 x y1 y2 e : R)
    (h1 : K.add (K.add (K.mul y1 y1) (K.mul (K.mul a1 x) y1)) (K.mul a3 y1) = gc K a2 a4 a6 x)
    (h2 : K.add (K.add (K.mul y2 y2) (K.mul (K.mul a1 x) y2)) (K.mul a3 y2) = gc K a2 a4 a6 x)
    (he : K.mul e (K.add (K.add (K.add y1 y2) (K.mul a1 x)) a3) = K.one) : y2 = y1 := by
  have k : y2 = K.add (K.add y1 (K.mul e (K.add (K.add (K.add (K.mul y2 y2) (K.mul (K.mul a1 x) y2)) (K.mul a3 y2))
      (K.neg (K.add (K.add (K.mul y1 y1) (K.mul (K.mul a1 x) y1)) (K.mul a3 y1))))))
      (K.mul (K.add y2 (K.neg y1)) (K.add K.one (K.neg (K.mul e (K.add (K.add (K.add y1 y2) (K.mul a1 x)) a3))))) := by
    lib_ring
  rw [k, h1, h2, he]
  lib_ring

theorem on_phi (a1 a2 a3 a4 a6 h k : R) (ha1 : a1 = K.add h h) (ha3 : a3 = K.add k k) :
    ∀ P : Pt R, OnW K a1 a2 a3 a4 a6 P →
      OnC K (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) (K.add a6 (K.mul k k)) (phi K h k P)
  | Pt.O, _ => True.intro
  | Pt.A x y, hP => by
    have hP' : K.add (K.add (K.mul y y) (K.mul (K.mul a1 x) y)) (K.mul a3 y) = gc K a2 a4 a6 x := hP
    show K.mul (K.add y (K.add (K.mul h x) k)) (K.add y (K.add (K.mul h x) k))
      = gc K (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) (K.add a6 (K.mul k k)) x
    subst ha1
    subst ha3
    have e : K.mul (K.add y (K.add (K.mul h x) k)) (K.add y (K.add (K.mul h x) k))
        = K.add (K.add (K.add (K.mul y y) (K.mul (K.mul (K.add h h) x) y)) (K.mul (K.add k k) y))
          (K.mul (K.add (K.mul h x) k) (K.add (K.mul h x) k)) := by
      lib_ring
    rw [e, hP']
    unfold gc
    lib_ring

theorem on_phi_inv (a1 a2 a3 a4 a6 h k : R) (ha1 : a1 = K.add h h) (ha3 : a3 = K.add k k) :
    ∀ P : Pt R,
      OnC K (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) (K.add a6 (K.mul k k)) (phi K h k P) →
      OnW K a1 a2 a3 a4 a6 P
  | Pt.O, _ => True.intro
  | Pt.A x y, hP => by
    have hP' : K.mul (K.add y (K.add (K.mul h x) k)) (K.add y (K.add (K.mul h x) k))
      = gc K (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) (K.add a6 (K.mul k k)) x := hP
    show K.add (K.add (K.mul y y) (K.mul (K.mul a1 x) y)) (K.mul a3 y) = gc K a2 a4 a6 x
    subst ha1
    subst ha3
    have e : K.add (K.add (K.mul y y) (K.mul (K.mul (K.add h h) x) y)) (K.mul (K.add k k) y)
        = K.add (K.mul (K.add y (K.add (K.mul h x) k)) (K.add y (K.add (K.mul h x) k)))
          (K.neg (K.mul (K.add (K.mul h x) k) (K.add (K.mul h x) k))) := by
      lib_ring
    rw [e, hP']
    unfold gc
    lib_ring

theorem phi_inj (h k : R) : ∀ P Q : Pt R, phi K h k P = phi K h k Q → P = Q
  | Pt.O, Pt.O, _ => rfl
  | Pt.O, Pt.A _ _, e => by
    have t : true = false := congrArg (ChordTwoTors.isO (R := R)) e
    have f : False := Bool.noConfusion t
    exact f.elim
  | Pt.A _ _, Pt.O, e => by
    have t : false = true := congrArg (ChordTwoTors.isO (R := R)) e
    have f : False := Bool.noConfusion t
    exact f.elim
  | Pt.A x y, Pt.A x' y', e => by
    have e' : Pt.A x (K.add y (K.add (K.mul h x) k)) = Pt.A x' (K.add y' (K.add (K.mul h x') k)) := e
    have ex : x = x' := (Pt.A.inj e').1
    have ey : K.add y (K.add (K.mul h x) k) = K.add y' (K.add (K.mul h x') k) := (Pt.A.inj e').2
    subst ex
    have k1 : y = K.add (K.add y (K.add (K.mul h x) k)) (K.neg (K.add (K.mul h x) k)) := by lib_ring
    have hy : y = y' := by
      rw [k1, ey]
      lib_ring
    rw [hy]

/-- phi carries the law of E to the law padd of E'. -/
theorem bridge2 (F : FD K) (a1 a2 a3 a4 a6 h k : R) (ha1 : a1 = K.add h h) (ha3 : a3 = K.add k k) :
    ∀ P Q : Pt R, OnW K a1 a2 a3 a4 a6 P → OnW K a1 a2 a3 a4 a6 Q →
      phi K h k (wadd K F a1 a2 a3 a4 P Q)
        = padd K F (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) (phi K h k P) (phi K h k Q)
  | Pt.O, Q, _, _ => rfl
  | Pt.A _ _, Pt.O, _, _ => rfl
  | Pt.A x1 y1, Pt.A x2 y2, hP, hQ => by
    have hP' : K.add (K.add (K.mul y1 y1) (K.mul (K.mul a1 x1) y1)) (K.mul a3 y1) = gc K a2 a4 a6 x1 := hP
    have hQ' : K.add (K.add (K.mul y2 y2) (K.mul (K.mul a1 x2) y2)) (K.mul a3 y2) = gc K a2 a4 a6 x2 := hQ
    subst ha1
    subst ha3
    show phi K h k (waddA K F (K.add h h) a2 (K.add k k) a4 x1 y1 x2 y2)
      = addA K F (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k)))
          x1 (K.add y1 (K.add (K.mul h x1) k)) x2 (K.add y2 (K.add (K.mul h x2) k))
    unfold waddA addA
    cases hx : F.isz (K.add x1 (K.neg x2)) with
    | false =>
      have hd := F.hi _ hx
      show phi K h k (chordW K (K.add h h) a2 (K.add k k) x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2))))
        = chordP K (K.add a2 (K.mul h h)) x1 (K.add y1 (K.add (K.mul h x1) k)) x2 (K.add y2 (K.add (K.mul h x2) k))
            (F.inv (K.add x1 (K.neg x2)))
      generalize F.inv (K.add x1 (K.neg x2)) = d at hd ⊢
      have hs : slope K (K.add y1 (K.add (K.mul h x1) k)) (K.add y2 (K.add (K.mul h x2) k)) d
          = K.add (K.mul (K.add y1 (K.neg y2)) d) h := by
        unfold slope
        have e : K.mul (K.add (K.add y1 (K.add (K.mul h x1) k)) (K.neg (K.add y2 (K.add (K.mul h x2) k)))) d
            = K.add (K.mul (K.add y1 (K.neg y2)) d) (K.mul h (K.mul d (K.add x1 (K.neg x2)))) := by
          lib_ring
        rw [e, hd]
        lib_ring
      unfold chordP ySum
      rw [hs]
      unfold chordW thirdW phi
      apply ptA_eq
      · unfold x3 pp
        lib_ring
      · unfold x3 pp cs
        lib_ring
    | true =>
      have ex := eq_of_isz K F x1 x2 hx
      subst ex
      have es : K.add (K.add y1 (K.add (K.mul h x1) k)) (K.add y2 (K.add (K.mul h x1) k))
          = K.add (K.add (K.add y1 y2) (K.mul (K.add h h) x1)) (K.add k k) := by
        lib_ring
      rw [es]
      cases hy : F.isz (K.add (K.add (K.add y1 y2) (K.mul (K.add h h) x1)) (K.add k k)) with
      | true => rfl
      | false =>
        have he := F.hi _ hy
        have hyy := (same_y K (K.add h h) a2 (K.add k k) a4 a6 x1 y1 y2 _ hP' hQ' he).symm
        subst hyy
        show phi K h k (tanW K (K.add h h) a2 (K.add k k) a4 x1 y1
            (F.inv (K.add (K.add (K.add y1 y1) (K.mul (K.add h h) x1)) (K.add k k))))
          = tanP K (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) x1 (K.add y1 (K.add (K.mul h x1) k))
              (F.inv (K.add (K.add (K.add y1 y1) (K.mul (K.add h h) x1)) (K.add k k)))
        generalize F.inv (K.add (K.add (K.add y1 y1) (K.mul (K.add h h) x1)) (K.add k k)) = e at he ⊢
        have ht : tslope K (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) x1 e
            = K.add (K.mul (tnum K (K.add h h) a2 a4 x1 y1) e) h := by
          unfold tslope
          have e1 : K.mul (dg K (K.add a2 (K.mul h h)) (K.add a4 (K.add (K.mul h k) (K.mul h k))) x1) e
              = K.add (K.mul (tnum K (K.add h h) a2 a4 x1 y1) e)
                  (K.mul h (K.mul e (K.add (K.add (K.add y1 y1) (K.mul (K.add h h) x1)) (K.add k k)))) := by
            unfold dg tnum
            lib_ring
          rw [e1, he]
          lib_ring
        unfold tanP
        rw [ht]
        unfold tanW thirdW phi
        apply ptA_eq
        · unfold x3t pp
          lib_ring
        · unfold x3t pp cs
          lib_ring

/-- **weier_bridge**: with an inverse i of 2, h = a_1 i, k = a_3 i, phi carries the law of the general Weierstrass
curve E to the law padd of E' : y^2 = x^3 + (a_2 + h^2) x^2 + (a_4 + 2hk) x + (a_6 + k^2). -/
theorem weier_bridge (F : FD K) (a1 a2 a3 a4 a6 i : R) (hi : K.mul i (K.add K.one K.one) = K.one) (P Q : Pt R)
    (hP : OnW K a1 a2 a3 a4 a6 P) (hQ : OnW K a1 a2 a3 a4 a6 Q) :
    phi K (K.mul a1 i) (K.mul a3 i) (wadd K F a1 a2 a3 a4 P Q)
      = padd K F (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
          (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i))))
          (phi K (K.mul a1 i) (K.mul a3 i) P) (phi K (K.mul a1 i) (K.mul a3 i) Q) := by
  have ha1 : a1 = K.add (K.mul a1 i) (K.mul a1 i) := by
    have e : K.add (K.mul a1 i) (K.mul a1 i) = K.mul a1 (K.mul i (K.add K.one K.one)) := by lib_ring
    rw [e, hi]
    lib_ring
  have ha3 : a3 = K.add (K.mul a3 i) (K.mul a3 i) := by
    have e : K.add (K.mul a3 i) (K.mul a3 i) = K.mul a3 (K.mul i (K.add K.one K.one)) := by lib_ring
    rw [e, hi]
    lib_ring
  exact bridge2 K F a1 a2 a3 a4 a6 (K.mul a1 i) (K.mul a3 i) ha1 ha3 P Q hP hQ

/-- **weier_assoc**: associativity of padd on E' gives associativity of the law of E. -/
theorem weier_assoc (F : FD K) (a1 a2 a3 a4 a6 i : R) (hi : K.mul i (K.add K.one K.one) = K.one)
    (hA : ∀ P Q S : Pt R,
      OnC K (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
        (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) (K.add a6 (K.mul (K.mul a3 i) (K.mul a3 i))) P →
      OnC K (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
        (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) (K.add a6 (K.mul (K.mul a3 i) (K.mul a3 i))) Q →
      OnC K (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
        (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) (K.add a6 (K.mul (K.mul a3 i) (K.mul a3 i))) S →
      padd K F (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
          (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i))))
          (padd K F (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
            (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) P Q) S
        = padd K F (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
          (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) P
          (padd K F (K.add a2 (K.mul (K.mul a1 i) (K.mul a1 i)))
            (K.add a4 (K.add (K.mul (K.mul a1 i) (K.mul a3 i)) (K.mul (K.mul a1 i) (K.mul a3 i)))) Q S))
    (P Q S : Pt R) (hP : OnW K a1 a2 a3 a4 a6 P) (hQ : OnW K a1 a2 a3 a4 a6 Q) (hS : OnW K a1 a2 a3 a4 a6 S) :
    wadd K F a1 a2 a3 a4 (wadd K F a1 a2 a3 a4 P Q) S = wadd K F a1 a2 a3 a4 P (wadd K F a1 a2 a3 a4 Q S) := by
  have ha1 : a1 = K.add (K.mul a1 i) (K.mul a1 i) := by
    have e : K.add (K.mul a1 i) (K.mul a1 i) = K.mul a1 (K.mul i (K.add K.one K.one)) := by lib_ring
    rw [e, hi]
    lib_ring
  have ha3 : a3 = K.add (K.mul a3 i) (K.mul a3 i) := by
    have e : K.add (K.mul a3 i) (K.mul a3 i) = K.mul a3 (K.mul i (K.add K.one K.one)) := by lib_ring
    rw [e, hi]
    lib_ring
  have oP := on_phi K a1 a2 a3 a4 a6 _ _ ha1 ha3 P hP
  have oQ := on_phi K a1 a2 a3 a4 a6 _ _ ha1 ha3 Q hQ
  have oS := on_phi K a1 a2 a3 a4 a6 _ _ ha1 ha3 S hS
  have bPQ := bridge2 K F a1 a2 a3 a4 a6 _ _ ha1 ha3 P Q hP hQ
  have bQS := bridge2 K F a1 a2 a3 a4 a6 _ _ ha1 ha3 Q S hQ hS
  have hPQ : OnW K a1 a2 a3 a4 a6 (wadd K F a1 a2 a3 a4 P Q) := by
    apply on_phi_inv K a1 a2 a3 a4 a6 _ _ ha1 ha3
    rw [bPQ]
    exact on_add K F _ _ _ _ _ oP oQ
  have hQS : OnW K a1 a2 a3 a4 a6 (wadd K F a1 a2 a3 a4 Q S) := by
    apply on_phi_inv K a1 a2 a3 a4 a6 _ _ ha1 ha3
    rw [bQS]
    exact on_add K F _ _ _ _ _ oQ oS
  apply phi_inj K (K.mul a1 i) (K.mul a3 i)
  rw [bridge2 K F a1 a2 a3 a4 a6 _ _ ha1 ha3 _ S hPQ hS, bPQ,
    bridge2 K F a1 a2 a3 a4 a6 _ _ ha1 ha3 P _ hP hQS, bQS]
  exact hA _ _ _ oP oQ oS

end

end WeierBridge

#print axioms WeierBridge.OnW
#print axioms WeierBridge.tnum
#print axioms WeierBridge.thirdW
#print axioms WeierBridge.chordW
#print axioms WeierBridge.tanW
#print axioms WeierBridge.waddA
#print axioms WeierBridge.wadd
#print axioms WeierBridge.phi
#print axioms WeierBridge.ptA_eq
#print axioms WeierBridge.same_y
#print axioms WeierBridge.on_phi
#print axioms WeierBridge.on_phi_inv
#print axioms WeierBridge.phi_inj
#print axioms WeierBridge.bridge2
#print axioms WeierBridge.weier_bridge
#print axioms WeierBridge.weier_assoc
