/-
  ym/N0Inst — T45, G78m 6f-A′-1d: N0Close.close applied to the actual theta sums.
    Sc x N     = ϑ₃(x) ϑ₃(x²)² ϑ₃(x⁴)⁴ ϑ₃(x⁸)⁴           (the scale S)
    bet y N    = ((1 + B(y⁴))² + B(y²) ϑ₃(y⁴)²)² + B(y) C²  (the right side of ThetaBound3.th4_bound3)
    Ed x N     = (2N+1)·2Mn(N) x^{(N+1)²}                  (the box error of ThetaDBound3.th4d_scaled)
    coreP x N  : 4 ϑ₃(x²)²ϑ₃(x⁴)² bet(x²) + (2+v) ϑ₃(x⁸)⁴ bet(x) + 2v ϑ₃(x²)²ϑ₃(x⁴)⁴ϑ₃(x⁸)⁴ Ed ≤ Sc · W_N · v,  v = 1 − x²
    inst       coreP x N ⇒ 0 ≤ W_N + (1 + x²) T_N(c² x^{c²}) − ϑ₄⁽ᴺ⁾(x)
    n0_pos     coreP x (2J+1) ⇒ 0 ≤ Σ_{m<J} pairT x m        (R_0 ≥ R_1 at truncation J)
  (plus the non-degeneracy v ≠ 0, Sc·ϑ₃ ≠ 0).  What remains of 6f-A′-1 is the inequality coreP.
  Lean 4 core only, no axioms.
-/
import ym.N0Close
import ym.N0Link
import ym.N0Aux
import ym.N0WLow
import ym.ThetaDBound3

namespace N0Inst

open YMChain LinkIntegral SU2Char ThetaBound3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the scale S = ϑ₃(x) ϑ₃(x²)² ϑ₃(x⁴)⁴ ϑ₃(x⁸)⁴ -/
def Sc (x : R) (N : Nat) : R :=
  K.mul (K.mul (th3 K x N) (K.mul (K.mul (th3 K (K.mul x x) N) (th3 K (K.mul x x) N))
      (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N))
        (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N)))))
    (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
        (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))
      (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
        (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)))

/-- the right side of th4_bound3 -/
def bet (y : R) (N : Nat) : R :=
  K.add
    (K.mul
      (K.add (K.mul (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
        (K.mul (bx K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N))))
      (K.add (K.mul (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
        (K.mul (bx K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))))
    (K.mul (bx K y N)
      (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
             (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))))

/-- the box error of th4d_scaled -/
def Ed (x : R) (N : Nat) : R :=
  QBinom.sumN K (fun _ => K.mul (AltDiff.two K) (K.mul (cN K (ThetaDErr2.Mn N)) (pwR K x ((N + 1) * (N + 1))))) (2 * N + 1)

/-- the remaining size inequality -/
def coreP (x : R) (N : Nat) : Prop :=
  O.le (K.add (K.add
      (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one))
        (K.mul (K.mul (th3 K (K.mul x x) N) (th3 K (K.mul x x) N))
          (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N)) (bet K (K.mul x x) N))))
      (K.mul (K.add (K.add K.one K.one) (K.add K.one (K.neg (K.mul x x))))
        (K.mul (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
            (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))
          (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
            (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))) (bet K x N))))
      (K.mul (K.add (K.add K.one (K.neg (K.mul x x))) (K.add K.one (K.neg (K.mul x x))))
        (K.mul (K.mul (K.mul (th3 K (K.mul x x) N) (th3 K (K.mul x x) N))
            (K.mul (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N))
              (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N))))
          (K.mul (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
              (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))
            (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)
              (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))) (Ed K x N)))))
    (K.mul (Sc K x N) (K.mul (GaussVar2.W K x N) (K.add K.one (K.neg (K.mul x x)))))

/-- scaled two-sided bound from a th4_bound3-type bound -/
theorem scale_bnd (h1 : O.le K.zero K.one) (c X β Bc : R) (hc : O.le K.zero c) (hl : O.le (K.neg Bc) X) (hu : O.le X β)
    (hB : O.le Bc β) : O.le (K.neg (K.mul c β)) (K.mul c X) ∧ O.le (K.mul c X) (K.mul c β) := by
  have nb : O.le (K.neg β) (K.neg Bc) := Signed.neg_le_neg K O _ _ hB
  exact ThetaDErr2.mul_bnd K O c β X hc ⟨O.le_trans _ _ _ nb hl, hu⟩

theorem bet_ge (y : R) (N : Nat) :
    O.le (K.mul (bx K y N)
      (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
             (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))))
      (bet K y N) := by
  have := O.add_le_add _ _ _ _ (ThetaBound.sq_nn K O
    (K.add (K.mul (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)))
        (K.mul (bx K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))))
    (O.le_refl (K.mul (bx K y N)
      (K.mul (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N)))
             (K.mul (th3 K (K.mul y y) N) (K.mul (th3 K (K.mul (K.mul y y) (K.mul y y)) N) (th3 K (K.mul (K.mul y y) (K.mul y y)) N))))))
  rw [K.zero_add] at this
  exact this

/-- reshaping identities (pure algebra) -/
theorem resh1 (A A2 A4 A8 b : R) :
    K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8))) b
      = K.mul (K.mul (K.mul A8 A8) (K.mul A8 A8)) (K.mul A (K.mul (K.mul (K.mul A2 (K.mul A4 A4)) (K.mul A2 (K.mul A4 A4))) b)) := by
  lib_ring

theorem resh2 (A A2 A4 A8 b : R) :
    K.mul (K.mul (K.mul A (K.mul (K.mul A2 A2) (K.mul (K.mul A4 A4) (K.mul A4 A4)))) (K.mul (K.mul A8 A8) (K.mul A8 A8))) b
      = K.mul (K.mul A (K.mul A2 (K.mul A4 A4))) (K.mul A2 (K.mul (K.mul (K.mul A4 (K.mul A8 A8)) (K.mul A4 (K.mul A8 A8))) b)) := by
  lib_ring

theorem two_mul_tU (u : Nat → R) : ∀ N, AltDiff.tU K (fun c => K.mul (AltDiff.two K) (u c)) N = K.mul (AltDiff.two K) (AltDiff.tU K u N)
  | 0 => rfl
  | N + 1 => by
    show K.add (AltDiff.tU K (fun c => K.mul (AltDiff.two K) (u c)) N) (K.mul (AltDiff.two K) (K.mul (AltDiff.two K) (u (N + 1))))
      = K.mul (AltDiff.two K) (K.add (AltDiff.tU K u N) (K.mul (AltDiff.two K) (u (N + 1))))
    rw [two_mul_tU u N]
    generalize AltDiff.tU K u N = T
    generalize u (N + 1) = w
    generalize AltDiff.two K = t
    lib_ring

theorem tU_ext (f g : Nat → R) (h : ∀ c, f c = g c) : ∀ N, AltDiff.tU K f N = AltDiff.tU K g N
  | 0 => h 0
  | N + 1 => by
    show K.add (AltDiff.tU K f N) (K.mul (AltDiff.two K) (f (N + 1))) = K.add (AltDiff.tU K g N) (K.mul (AltDiff.two K) (g (N + 1)))
    rw [tU_ext f g h N, h (N + 1)]

/-- U′ = 2 Σ c² (x²)^{c²} -/
theorem Up_eq (x : R) (N : Nat) : AltDiff.tU K (ThetaDErr2.f2d K x) N
    = K.mul (AltDiff.two K) (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K (K.mul x x) (c * c))) N) := by
  rw [← two_mul_tU K]
  apply tU_ext K
  intro c
  show K.mul (cN K (2 * (c * c))) (pwR K x (2 * (c * c))) = K.mul (AltDiff.two K) (K.mul (cN K (c * c)) (pwR K (K.mul x x) (c * c)))
  rw [ThetaBound.pw_sq K x (c * c), show 2 * (c * c) = c * c + c * c by lib_nat, SU2Char.cN_add K (c * c) (c * c)]
  show _ = K.mul (K.add K.one K.one) _
  generalize cN K (c * c) = q
  generalize pwR K x (c * c + c * c) = p
  lib_ring


/-- **instantiation**: coreP ⇒ 0 ≤ W + (1 + x²) b′ − b -/
theorem inst (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat)
    (hcore : coreP K O x N) (hv : K.add K.one (K.neg (K.mul x x)) ≠ K.zero)
    (hSA : K.mul (Sc K x N) (th3 K x N) ≠ K.zero) :
    O.le K.zero (K.add (K.add (GaussVar2.W K x N)
        (K.mul (K.add K.one (K.mul x x)) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N)))
      (K.neg (AltDiff.tS K (fun c => pwR K x (c * c)) N))) := by
  have q2 := sq_unit K O x hx0 hx1
  have q4 := sq_unit K O (K.mul x x) q2.1 q2.2
  have q8 := sq_unit K O (K.mul (K.mul x x) (K.mul x x)) q4.1 q4.2
  have th3n : ∀ y, O.le K.zero y → O.le K.zero (th3 K y N) := fun y hy =>
    ThetaDBound.tU_nn K O h1 _ (fun c => ThetaDup5.pw_nn K O y hy h1 _) N
  have bxn : ∀ y, O.le K.zero y → O.le K.zero (bx K y N) := fun y hy =>
    ThetaBound.sumN_const_nn K O _ (O.mul_nonneg _ _ (ThetaDup5.two_nn K O h1) (ThetaDup5.pw_nn K O y hy h1 _)) _
  have betn : ∀ y, O.le K.zero y → O.le K.zero (bet K y N) := fun y hy =>
    O.le_trans _ _ _ (O.mul_nonneg _ _ (bxn y hy) (ThetaBound.sq_nn K O _)) (bet_ge K O y N)
  have hA := th3n x hx0
  have hA2 := th3n (K.mul x x) q2.1
  have hA4 := th3n (K.mul (K.mul x x) (K.mul x x)) q4.1
  have hA8 := th3n (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) q8.1
  have hE : O.le K.zero (Ed K x N) := ThetaBound.sumN_const_nn K O _
    (O.mul_nonneg _ _ (ThetaDup5.two_nn K O h1) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O x hx0 h1 _))) _
  have hW := N0WLow.W_nn K O h1 x hx0 hx1 N
  have hap : O.le K.zero (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N) :=
    ThetaDBound.tU_nn K O h1 _ (fun c => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O x hx0 h1 _)) N
  have hUp : O.le K.zero (AltDiff.tU K (ThetaDErr2.f2d K x) N) :=
    ThetaDBound.tU_nn K O h1 _ (fun c => O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (ThetaDup5.pw_nn K O x hx0 h1 _)) N
  have hm1 : O.le (K.mul (K.add K.one (K.neg (K.mul x x))) (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N))
      (th3 K x N) := N0Aux.mom_le K O h1 x hx0 hx1 N
  have hm2 : O.le (K.mul (K.add K.one (K.neg (K.mul (K.mul x x) (K.mul x x)))) (AltDiff.tU K (ThetaDErr2.f2d K x) N))
      (K.add (th3 K (K.mul x x) N) (th3 K (K.mul x x) N)) := by
    rw [Up_eq K x N]
    have m := N0Aux.mom_le K O h1 (K.mul x x) q2.1 q2.2 N
    change O.le _ (th3 K (K.mul x x) N) at m
    have mm := O.add_le_add _ _ _ _ m m
    generalize AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K (K.mul x x) (c * c))) N = M at mm ⊢
    generalize th3 K (K.mul x x) N = a2 at mm ⊢
    exact O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by
      show K.mul (K.add K.one (K.neg (K.mul (K.mul x x) (K.mul x x)))) (K.mul (K.add K.one K.one) M)
        = K.add (K.mul (K.add K.one (K.neg (K.mul (K.mul x x) (K.mul x x)))) M) (K.mul (K.add K.one (K.neg (K.mul (K.mul x x) (K.mul x x)))) M)
      lib_ring)) mm
  -- scaled ϑ₄ bounds
  have t1 := th4_bound3 K O h1 x hx0 hx1 N
  have t2 := th4_bound3 K O h1 (K.mul x x) q2.1 q2.2 N
  have r1 := bet_ge K O x N
  have r2 := bet_ge K O (K.mul x x) N
  have c8 : O.le K.zero (K.mul (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N)) (K.mul (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ hA8 hA8) (O.mul_nonneg _ _ hA8 hA8)
  have c2 : O.le K.zero (K.mul (th3 K x N) (K.mul (th3 K (K.mul x x) N) (K.mul (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N)))) :=
    O.mul_nonneg _ _ hA (O.mul_nonneg _ _ hA2 (O.mul_nonneg _ _ hA4 hA4))
  have hb1 := scale_bnd K O h1 _ _ _ _ c8 t1.1 t1.2 r1
  have hb2 := scale_bnd K O h1 _ _ _ _ c2 t2.1 t2.2 r2
  rw [← resh1 K] at hb1
  rw [← resh2 K] at hb2
  have hb2eq : AltDiff.tS K (ThetaDup5.f2 K x) N = th4 K (K.mul x x) N :=
    ThetaBound.tS_ext K _ _ (fun c => (ThetaBound.pw_sq K x (c * c)).symm) N
  rw [← hb2eq] at hb2
  have hS : O.le K.zero (Sc K x N) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA
    (O.mul_nonneg _ _ (O.mul_nonneg _ _ hA2 hA2) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hA4 hA4) (O.mul_nonneg _ _ hA4 hA4)))) c8
  have td := ThetaDBound3.th4d_scaled K O h1 x hx0 hx1 N (Sc K x N) _ _ hS (O.mul_nonneg _ _ c2 (betn _ q2.1)) hb1 hb2
  exact N0Close.close K O (th3 K x N) (th3 K (K.mul x x) N) (th3 K (K.mul (K.mul x x) (K.mul x x)) N) (th3 K (K.mul (K.mul (K.mul x x) (K.mul x x)) (K.mul (K.mul x x) (K.mul x x))) N) (GaussVar2.W K x N) (K.mul x x)
    (AltDiff.tS K (fun c => pwR K x (c * c)) N) (AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N)
    (AltDiff.tU K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) N) (AltDiff.tU K (ThetaDErr2.f2d K x) N)
    (bet K x N) (bet K (K.mul x x) N) (Ed K x N)
    hA hA2 hA4 hA8 hW q2.1 q2.2 (betn x hx0) (betn _ q2.1) hE hap hUp hm1 hm2 hb1.2 td.1 hcore hv hSA

/-- **R_0 ≥ R_1 at truncation J, given the size inequality** -/
theorem n0_pos (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (J : Nat)
    (hcore : coreP K O x (2 * J + 1)) (hv : K.add K.one (K.neg (K.mul x x)) ≠ K.zero)
    (hSA : K.mul (Sc K x (2 * J + 1)) (th3 K x (2 * J + 1)) ≠ K.zero) :
    O.le K.zero (N0Split.sumT K x J) := by
  have i := inst K O h1 x hx0 hx1 (2 * J + 1) hcore hv hSA
  have l := N0Link.n0_low K O h1 x hx0 hx1 J
  have t := O.le_trans _ _ _ (O.le_trans _ _ _ i (N0Close.le_eq K O _ _ (by
    generalize GaussVar2.W K x (2 * J + 1) = w
    generalize AltDiff.tS K (fun c => K.mul (cN K (c * c)) (pwR K x (c * c))) (2 * J + 1) = bp
    generalize AltDiff.tS K (fun c => pwR K x (c * c)) (2 * J + 1) = b
    show _ = K.add w (K.add (K.mul (K.add K.one (K.mul x x)) bp) (K.neg b))
    lib_ring))) l
  generalize N0Split.sumT K x J = s at t
  apply N0Small.half_nn K O
  apply N0Small.half_nn K O
  exact O.le_trans _ _ _ t (N0Close.le_eq K O _ _ (by show K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) s = _; lib_ring))

end N0Inst

#print axioms N0Inst.scale_bnd
#print axioms N0Inst.bet_ge
#print axioms N0Inst.resh1
#print axioms N0Inst.resh2
#print axioms N0Inst.two_mul_tU
#print axioms N0Inst.tU_ext
#print axioms N0Inst.Up_eq
#print axioms N0Inst.inst
#print axioms N0Inst.n0_pos
