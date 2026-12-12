/-
  ym/CertSound — T45, middle range, step 1: soundness of fixed-point bounds for sums (the kernel-checked certificate).

  A list x of field elements is bracketed at scale E by natural-number lists l, u when, entrywise,
      cN(l_n) ≤ x_n · E ≤ cN(u_n)   and   0 ≤ x_n.
  The certificate (work/cert) supplies such brackets; the Lean kernel checks the natural-number inequalities with
  Nat.ble (axiom-free, kernel-accelerated). Here:
    dotN           Σ_i l_i · g(m+i) over ℕ
    dot_bracket    if a is bracketed by (la, ua) at scale E and g is bracketed by (gl, gu) at scale E', then
                   cN(Σ la_i gl_i) ≤ (Σ a_i g_i) · (E E') ≤ cN(Σ ua_i gu_i)
  (used twice for the Clebsch–Gordan product sums c_n = Σ_j a_j Σ_k b_k cg(j,k,n)).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.WilsonCone

namespace CertSound

open YMChain LinkIntegral SU2Haar SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- bracket predicate -/
def Brk (E : R) : List R → List Nat → List Nat → Prop
  | [], [], [] => True
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False
  | x :: xs, l :: ls, u :: us => (O.le K.zero x ∧ O.le (cN K l) (K.mul x E) ∧ O.le (K.mul x E) (cN K u)) ∧ Brk E xs ls us

def dotN : Nat → List Nat → (Nat → Nat) → Nat
  | _, [], _ => 0
  | m, c :: l, g => c * g m + dotN (m + 1) l g

/-- **Bracketing a sum.** -/
theorem dot_bracket (h1 : O.le K.zero K.one) (E E' : R) (hE : O.le K.zero E) (hE' : O.le K.zero E')
    (g : Nat → R) (gl gu : Nat → Nat)
    (hg : ∀ j, O.le K.zero (g j) ∧ O.le (cN K (gl j)) (K.mul (g j) E') ∧ O.le (K.mul (g j) E') (cN K (gu j))) :
    ∀ (m : Nat) (a : List R) (la ua : List Nat), Brk K O E a la ua →
      O.le K.zero (dot K m a g) ∧
      O.le (cN K (dotN m la gl)) (K.mul (dot K m a g) (K.mul E E')) ∧
      O.le (K.mul (dot K m a g) (K.mul E E')) (cN K (dotN m ua gu))
  | _, [], [], [], _ => ⟨O.le_refl _, by
      show O.le K.zero (K.mul K.zero _); rw [K.mul_comm, DetChain.mul_zero]; exact O.le_refl _, by
      show O.le (K.mul K.zero _) K.zero; rw [K.mul_comm, DetChain.mul_zero]; exact O.le_refl _⟩
  | m, x :: a, l :: la, u :: ua, h => by
    obtain ⟨⟨hx0, hxl, hxu⟩, hr⟩ := h
    obtain ⟨g0, gl', gu'⟩ := hg m
    obtain ⟨r0, rl, ru⟩ := dot_bracket h1 E E' hE hE' g gl gu hg (m + 1) a la ua hr
    have ex : K.mul (dot K m (x :: a) g) (K.mul E E')
        = K.add (K.mul (K.mul x E) (K.mul (g m) E')) (K.mul (dot K (m + 1) a g) (K.mul E E')) := by
      show K.mul (K.add (K.mul x (g m)) (dot K (m + 1) a g)) (K.mul E E') = _
      lib_ring
    refine ⟨?_, ?_, ?_⟩
    · have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ hx0 g0) r0; rw [K.zero_add] at this; exact this
    · rw [ex]
      show O.le (cN K (l * gl m + dotN (m + 1) la gl)) _
      rw [SU2Char.cN_add, SU2CharExp.cN_mul]
      refine O.add_le_add _ _ _ _ ?_ rl
      -- cN l · cN (gl m) ≤ (x E) · (g E')
      have a1 := O.mul_le_mul_right _ _ _ hxl (SU2CharExp.cN_nn K O h1 (gl m))
      have a2 := O.mul_le_mul_right _ _ _ gl' (O.mul_nonneg _ _ hx0 hE)
      rw [K.mul_comm (cN K (gl m)) (K.mul x E), K.mul_comm (K.mul (g m) E') (K.mul x E)] at a2
      exact O.le_trans _ _ _ a1 a2
    · rw [ex]
      show O.le _ (cN K (u * gu m + dotN (m + 1) ua gu))
      rw [SU2Char.cN_add, SU2CharExp.cN_mul]
      refine O.add_le_add _ _ _ _ ?_ ru
      have a1 := O.mul_le_mul_right _ _ _ gu' (O.mul_nonneg _ _ hx0 hE)
      rw [K.mul_comm (K.mul (g m) E') (K.mul x E), K.mul_comm (cN K (gu m)) (K.mul x E)] at a1
      have a2 := O.mul_le_mul_right _ _ _ hxu (SU2CharExp.cN_nn K O h1 (gu m))
      exact O.le_trans _ _ _ a1 a2
  | _, [], [], _ :: _, h => h.elim
  | _, [], _ :: _, _, h => h.elim
  | _, _ :: _, [], _, h => h.elim
  | _, _ :: _, _ :: _, [], h => h.elim

/-- natural-number Clebsch–Gordan sum -/
def cgcN (la lb : List Nat) (n : Nat) : Nat := dotN 0 la (fun j => dotN 0 lb (fun k => Fusion.cg j k n))

/-- **Bracketing a Clebsch–Gordan product sum** at scale E·(E·1). -/
theorem cgc_bracket (h1 : O.le K.zero K.one) (E : R) (hE : O.le K.zero E) (a b : List R) (la ua lb ub : List Nat)
    (ha : Brk K O E a la ua) (hb : Brk K O E b lb ub) (n : Nat) :
    O.le K.zero (MigdalCone.cgc K a b n) ∧
    O.le (cN K (cgcN la lb n)) (K.mul (MigdalCone.cgc K a b n) (K.mul E (K.mul E K.one))) ∧
    O.le (K.mul (MigdalCone.cgc K a b n) (K.mul E (K.mul E K.one))) (cN K (cgcN ua ub n)) := by
  have inner : ∀ j, O.le K.zero (dot K 0 b (fun k => cN K (Fusion.cg j k n))) ∧
      O.le (cN K (dotN 0 lb (fun k => Fusion.cg j k n))) (K.mul (dot K 0 b (fun k => cN K (Fusion.cg j k n))) (K.mul E K.one)) ∧
      O.le (K.mul (dot K 0 b (fun k => cN K (Fusion.cg j k n))) (K.mul E K.one)) (cN K (dotN 0 ub (fun k => Fusion.cg j k n))) := by
    intro j
    exact dot_bracket K O h1 E K.one hE h1 (fun k => cN K (Fusion.cg j k n)) (fun k => Fusion.cg j k n)
      (fun k => Fusion.cg j k n)
      (fun k => ⟨SU2CharExp.cN_nn K O h1 _, by rw [K.mul_comm, K.one_mul]; exact O.le_refl _,
        by rw [K.mul_comm, K.one_mul]; exact O.le_refl _⟩) 0 b lb ub hb
  exact dot_bracket K O h1 E (K.mul E K.one) hE (by rw [K.mul_comm, K.one_mul]; exact hE) _ _ _ inner 0 a la ua ha

variable (F : OField.OF K O)

/-- **Bracketing a quotient.** If cN(SLp) ≤ p·E₂ ≤ cN(SUp), cN(SLq) ≤ q·E₂ ≤ cN(SUq), q > 0, E₂ > 0 and the natural
  numbers satisfy u·SLq ≥ SUp·D, l·SUq ≤ SLp·D, then cN(l) ≤ (p/q)·cN(D) ≤ cN(u). -/
theorem quot_bracket (h1 : O.le K.zero K.one) (p q E2 : R) (SLp SUp SLq SUq D l u : Nat)
    (hp0 : O.le K.zero p) (hq0 : O.le K.zero q) (hq : q ≠ K.zero) (hE0 : O.le K.zero E2) (hE : E2 ≠ K.zero)
    (hpL : O.le (cN K SLp) (K.mul p E2)) (hpU : O.le (K.mul p E2) (cN K SUp))
    (hqL : O.le (cN K SLq) (K.mul q E2)) (hqU : O.le (K.mul q E2) (cN K SUq))
    (cu : SUp * D ≤ u * SLq) (cl : l * SUq ≤ SLp * D) :
    O.le K.zero (K.mul p (F.inv q)) ∧
    O.le (cN K l) (K.mul (K.mul p (F.inv q)) (cN K D)) ∧ O.le (K.mul (K.mul p (F.inv q)) (cN K D)) (cN K u) := by
  have iq := F.inv_pos q hq0 hq
  have qi := F.mul_inv q hq
  have dn := SU2CharExp.cN_nn K O h1 D
  refine ⟨O.mul_nonneg _ _ hp0 iq, ?_, ?_⟩
  · -- l q E2 ≤ p D E2  ⇒  l q ≤ p D  ⇒  l ≤ (p/q) D
    have a1 := O.mul_le_mul_right _ _ _ hqU (SU2CharExp.cN_nn K O h1 l)
    have a2 := SU2CharExp.cN_mono K O h1 _ _ cl
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul] at a2
    have a3 := O.mul_le_mul_right _ _ _ hpL dn
    have chain := O.le_trans _ _ _ (O.le_trans _ _ _ (by rw [K.mul_comm (K.mul q E2) (cN K l), K.mul_comm (cN K SUq) (cN K l)] at a1; exact a1) a2) a3
    -- chain : cN l · (q E2) ≤ (p E2) · cN D
    have e1 : K.mul (cN K l) (K.mul q E2) = K.mul (K.mul (cN K l) q) E2 := by lib_ring
    have e2 : K.mul (K.mul p E2) (cN K D) = K.mul (K.mul p (cN K D)) E2 := by lib_ring
    rw [e1, e2] at chain
    have c := O.pos_cancel _ _ _ hE0 hE chain
    have m := O.mul_le_mul_right _ _ _ c iq
    have e3 : K.mul (K.mul (cN K l) q) (F.inv q) = cN K l := by
      rw [K.mul_assoc, qi, K.mul_comm, K.one_mul]
    have e4 : K.mul (K.mul p (cN K D)) (F.inv q) = K.mul (K.mul p (F.inv q)) (cN K D) := by lib_ring
    rw [e3, e4] at m; exact m
  · have a1 := O.mul_le_mul_right _ _ _ hpU dn
    have a2 := SU2CharExp.cN_mono K O h1 _ _ cu
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul] at a2
    have a3 := O.mul_le_mul_right _ _ _ hqL (SU2CharExp.cN_nn K O h1 u)
    rw [K.mul_comm (cN K SLq), K.mul_comm (K.mul q E2)] at a3
    have chain := O.le_trans _ _ _ (O.le_trans _ _ _ a1 a2) a3
    -- chain : (p E2) cN D ≤ cN u · (q E2)
    have e1 : K.mul (K.mul p E2) (cN K D) = K.mul (K.mul p (cN K D)) E2 := by lib_ring
    have e2 : K.mul (cN K u) (K.mul q E2) = K.mul (K.mul (cN K u) q) E2 := by lib_ring
    rw [e1, e2] at chain
    have c := O.pos_cancel _ _ _ hE0 hE chain
    have m := O.mul_le_mul_right _ _ _ c iq
    have e3 : K.mul (K.mul (cN K u) q) (F.inv q) = cN K u := by
      rw [K.mul_assoc, qi, K.mul_comm, K.one_mul]
    have e4 : K.mul (K.mul p (cN K D)) (F.inv q) = K.mul (K.mul p (F.inv q)) (cN K D) := by lib_ring
    rw [e3, e4] at m; exact m

theorem cN_pow (a : Nat) : ∀ k, cN K (a ^ k) = pwR K (cN K a) k
  | 0 => SU2CharExp.cN_one K
  | k + 1 => by show cN K (a ^ k * a) = K.mul (pwR K (cN K a) k) (cN K a); rw [SU2CharExp.cN_mul, cN_pow a k]

/-- **Bracketing the decimation** x = y⁴ / d³ (d = cN(n+1)): from cN(l) ≤ y·cN(D) ≤ cN(u) and the natural-number checks
  u⁴ ≤ u'·(n+1)³·D³, l'·(n+1)³·D³ ≤ l⁴, get cN(l') ≤ x·cN(D) ≤ cN(u'). -/
theorem dec_bracket (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (y : R) (n D l u l' u' : Nat) (hD : 1 ≤ D)
    (hy0 : O.le K.zero y) (hyL : O.le (cN K l) (K.mul y (cN K D))) (hyU : O.le (K.mul y (cN K D)) (cN K u))
    (cu : u ^ 4 ≤ u' * (n + 1) ^ 3 * D ^ 3) (cl : l' * (n + 1) ^ 3 * D ^ 3 ≤ l ^ 4) :
    let x := K.mul (pwR K y 4) (pwR K (F.inv (cN K (n + 1))) 3)
    O.le K.zero x ∧ O.le (cN K l') (K.mul x (cN K D)) ∧ O.le (K.mul x (cN K D)) (cN K u') := by
  intro x
  have dp := SU2CharExp.pos_of_ge_one K O h1 h10 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  have Dp := SU2CharExp.pos_of_ge_one K O h1 h10 D hD
  let d := cN K (n + 1)
  let i := F.inv d
  have ip := F.inv_pos d dp.1 dp.2
  have di := F.mul_inv d dp.2
  have D3p : O.le K.zero (pwR K (cN K D) 3) := AreaLower.pw_nn K O _ Dp.1 h1 3
  have D3n : pwR K (cN K D) 3 ≠ K.zero := SpecGap.pw_ne K O h1 _ Dp.1 Dp.2 3
  have i3p : O.le K.zero (pwR K i 3) := AreaLower.pw_nn K O _ ip h1 3
  -- key identity: x·D·D³·d³ = (yD)⁴
  have key : K.mul (K.mul (K.mul x (cN K D)) (pwR K (cN K D) 3)) (pwR K d 3) = pwR K (K.mul y (cN K D)) 4 := by
    show K.mul (K.mul (K.mul (K.mul (pwR K y 4) (pwR K i 3)) (cN K D)) (pwR K (cN K D) 3)) (pwR K d 3) = _
    have : K.mul (K.mul (K.mul (K.mul (pwR K y 4) (pwR K i 3)) (cN K D)) (pwR K (cN K D) 3)) (pwR K d 3)
        = K.mul (K.mul (pwR K y 4) (K.mul (cN K D) (pwR K (cN K D) 3))) (pwR K (K.mul d i) 3) := by
      rw [GKS2.pwR_mul]; lib_ring
    rw [this, di, SU2Strong4D.pw_one, K.mul_comm _ K.one, K.one_mul, GKS2.pwR_mul]
    show _ = K.mul (pwR K y 4) (K.mul (K.mul (K.mul (K.mul K.one (cN K D)) (cN K D)) (cN K D)) (cN K D))
    show K.mul (pwR K y 4) (K.mul (cN K D) (K.mul (K.mul (K.mul K.one (cN K D)) (cN K D)) (cN K D))) = _
    lib_ring
  have x0 : O.le K.zero x := O.mul_nonneg _ _ (AreaLower.pw_nn K O y hy0 h1 4) i3p
  have yD0 : O.le K.zero (K.mul y (cN K D)) := O.mul_nonneg _ _ hy0 Dp.1
  have d3p : O.le K.zero (pwR K d 3) := AreaLower.pw_nn K O _ dp.1 h1 3
  have d3n : pwR K d 3 ≠ K.zero := SpecGap.pw_ne K O h1 _ dp.1 dp.2 3
  have Dd0 : O.le K.zero (K.mul (pwR K (cN K D) 3) (pwR K d 3)) := O.mul_nonneg _ _ D3p d3p
  have Ddn : K.mul (pwR K (cN K D) 3) (pwR K d 3) ≠ K.zero := fun e => D3n (O.pos_mul_eq_zero _ _ d3p d3n
    (by rw [K.mul_comm]; exact e))
  have keyR : K.mul (K.mul x (cN K D)) (K.mul (pwR K (cN K D) 3) (pwR K d 3)) = pwR K (K.mul y (cN K D)) 4 := by
    rw [← key]; lib_ring
  refine ⟨x0, ?_, ?_⟩
  · -- cN l' · (D³ d³) ≤ cN(l')(n+1)³D³ ≤ l⁴ ≤ (yD)⁴ = x D (D³ d³)
    have c1 := SU2CharExp.cN_mono K O h1 _ _ cl
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, cN_pow, cN_pow, cN_pow] at c1
    have c2 := SU2Strong4D.pw_mono K O h1 _ _ (SU2CharExp.cN_nn K O h1 l) hyL 4
    have c3 := O.le_trans _ _ _ c1 c2
    rw [← keyR] at c3
    have e : K.mul (K.mul (cN K l') (pwR K d 3)) (pwR K (cN K D) 3) = K.mul (cN K l') (K.mul (pwR K (cN K D) 3) (pwR K d 3)) := by lib_ring
    rw [e] at c3
    exact O.pos_cancel _ _ _ Dd0 Ddn c3
  · have c1 := SU2CharExp.cN_mono K O h1 _ _ cu
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, cN_pow, cN_pow, cN_pow] at c1
    have c2 := SU2Strong4D.pw_mono K O h1 _ _ yD0 hyU 4
    have c3 := O.le_trans _ _ _ c2 c1
    rw [← keyR] at c3
    have e : K.mul (K.mul (cN K u') (pwR K d 3)) (pwR K (cN K D) 3) = K.mul (cN K u') (K.mul (pwR K (cN K D) 3) (pwR K d 3)) := by lib_ring
    rw [e] at c3
    exact O.pos_cancel _ _ _ Dd0 Ddn c3

/-- the certificate check for a normalised product -/
def checkQ (la ua lb ub : List Nat) (D : Nat) : Nat → List Nat → List Nat → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | _, _ :: _, [] => false
  | m, l :: ls, u :: us =>
    (Nat.ble (cgcN ua ub m * D) (u * cgcN la lb 0) && Nat.ble (l * cgcN ua ub 0) (cgcN la lb m * D)) &&
      checkQ la ua lb ub D (m + 1) ls us

theorem and_true_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h
theorem and_true_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

/-- **A passing product check brackets the normalised product.** -/
theorem nprod_bracket (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D : Nat) (hD : 1 ≤ D)
    (a b : List R) (la ua lb ub : List Nat) (ha : Brk K O (cN K D) a la ua) (hb : Brk K O (cN K D) b lb ub)
    (h0 : 1 ≤ cgcN la lb 0) :
    ∀ (m : Nat) (l' u' : List Nat), checkQ la ua lb ub D m l' u' = true →
      Brk K O (cN K D) (MigdalCone.lmap (fun n => K.mul (MigdalCone.cgc K a b n) (F.inv (MigdalCone.cgc K a b 0))) m l'.length) l' u'
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => Bool.noConfusion h
  | _, _ :: _, [], h => Bool.noConfusion h
  | m, l :: ls, u :: us, h => by
    have hc := and_true_l h
    have hr := and_true_r h
    have cu := Nat.le_of_ble_eq_true (and_true_l hc)
    have cl := Nat.le_of_ble_eq_true (and_true_r hc)
    have Dp := SU2CharExp.pos_of_ge_one K O h1 h10 D hD
    let E2 := K.mul (cN K D) (K.mul (cN K D) K.one)
    have E20 : O.le K.zero E2 := O.mul_nonneg _ _ Dp.1 (O.mul_nonneg _ _ Dp.1 h1)
    have E2n : E2 ≠ K.zero := by
      intro e
      have : K.mul (cN K D) K.one = K.zero := O.pos_mul_eq_zero _ _ Dp.1 Dp.2 e
      rw [K.mul_comm, K.one_mul] at this; exact Dp.2 this
    obtain ⟨p0, pL, pU⟩ := cgc_bracket K O h1 (cN K D) Dp.1 a b la ua lb ub ha hb m
    obtain ⟨q0, qL, qU⟩ := cgc_bracket K O h1 (cN K D) Dp.1 a b la ua lb ub ha hb 0
    have qn : MigdalCone.cgc K a b 0 ≠ K.zero := by
      intro e
      rw [e, K.mul_comm, DetChain.mul_zero] at qL
      have g := SU2CharExp.cN_mono K O h1 1 _ h0
      rw [SU2CharExp.cN_one] at g
      exact h10 (O.le_antisymm _ _ (O.le_trans _ _ _ g qL) h1)
    have qb := quot_bracket K O F h1 (MigdalCone.cgc K a b m) (MigdalCone.cgc K a b 0) E2
      (cgcN la lb m) (cgcN ua ub m) (cgcN la lb 0) (cgcN ua ub 0) D l u p0 q0 qn E20 E2n pL pU qL qU
      cu cl
    exact ⟨⟨qb.1, qb.2.1, qb.2.2⟩, nprod_bracket h1 h10 D hD a b la ua lb ub ha hb h0 (m + 1) ls us hr⟩

/-- the certificate check for the decimation -/
def checkD (D : Nat) : Nat → List Nat → List Nat → List Nat → List Nat → Bool
  | _, [], [], [], [] => true
  | m, l :: ls, u :: us, l' :: ls', u' :: us' =>
    (Nat.ble (u ^ 4) (u' * (m + 1) ^ 3 * D ^ 3) && Nat.ble (l' * (m + 1) ^ 3 * D ^ 3) (l ^ 4)) && checkD D (m + 1) ls us ls' us'
  | _, [], [], [], _ :: _ => false
  | _, [], [], _ :: _, _ => false
  | _, [], _ :: _, _, _ => false
  | _, _ :: _, [], _, _ => false
  | _, _ :: _, _ :: _, [], _ => false
  | _, _ :: _, _ :: _, _ :: _, [] => false

/-- **A passing decimation check brackets the decimated list.** -/
theorem dec_list_bracket (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D : Nat) (hD : 1 ≤ D) :
    ∀ (m : Nat) (y : List R) (l u l' u' : List Nat), Brk K O (cN K D) y l u → checkD D m l u l' u' = true →
      Brk K O (cN K D) (MigdalCone.decM K O F m y) l' u'
  | _, [], [], [], [], [], _, _ => trivial
  | m, x :: y, l :: ls, u :: us, l' :: ls', u' :: us', hb, hc => by
    have c1 := and_true_l hc
    have cu := Nat.le_of_ble_eq_true (and_true_l c1)
    have cl := Nat.le_of_ble_eq_true (and_true_r c1)
    have db := dec_bracket K O F h1 h10 x m D l u l' u' hD hb.1.1 hb.1.2.1 hb.1.2.2 cu cl
    exact ⟨⟨db.1, db.2.1, db.2.2⟩, dec_list_bracket h1 h10 D hD (m + 1) y ls us ls' us' hb.2 (and_true_r hc)⟩
  | _, [], [], [], [], _ :: _, _, h => Bool.noConfusion h
  | _, [], [], [], _ :: _, _, _, h => Bool.noConfusion h
  | _, [], [], _ :: _, _, _, h, _ => h.elim
  | _, [], _ :: _, _, _, _, h, _ => h.elim
  | _, _ :: _, [], _, _, _, h, _ => h.elim
  | _, _ :: _, _ :: _, [], _, _, h, _ => h.elim
  | _, _ :: _, _ :: _, _ :: _, [], _, _, h => Bool.noConfusion h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => Bool.noConfusion h

/-- the certificate check for one 4D Migdal step -/
def checkStep (D L : Nat) (la ua l2 u2 l4 u4 lo uo : List Nat) : Bool :=
  Nat.ble 1 (cgcN la la 0) && checkQ la ua la ua D 0 l2 u2 && Nat.beq l2.length (L + 1) &&
  Nat.ble 1 (cgcN l2 l2 0) && checkQ l2 u2 l2 u2 D 0 l4 u4 && Nat.beq l4.length (L + 1) &&
  checkD D 0 l4 u4 lo uo

/-- **A passing step check brackets the output of one Migdal step.** -/
theorem step_bracket (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D L : Nat) (hD : 1 ≤ D)
    (a : List R) (la ua l2 u2 l4 u4 lo uo : List Nat) (ha : Brk K O (cN K D) (K.one :: a) la ua)
    (hc : checkStep D L la ua l2 u2 l4 u4 lo uo = true) :
    Brk K O (cN K D) (MigdalCone.mk K O F L a) lo uo := by
  have c6 := and_true_l hc; have c7 := and_true_r hc
  have c5 := and_true_l c6; have h6 := and_true_r c6
  have c4 := and_true_l c5; have h5 := and_true_r c5
  have c3 := and_true_l c4; have h4 := and_true_r c4
  have c2 := and_true_l c3; have h3 := and_true_r c3
  have c1 := and_true_l c2; have h2 := and_true_r c2
  have s0 := Nat.le_of_ble_eq_true c1
  have s2 := Nat.le_of_ble_eq_true h4
  have len2 : l2.length = L + 1 := Nat.eq_of_beq_eq_true h3
  have len4 : l4.length = L + 1 := Nat.eq_of_beq_eq_true h6
  have b2 := nprod_bracket K O F h1 h10 D hD _ _ la ua la ua ha ha s0 0 l2 u2 h2
  rw [len2] at b2
  have b4 := nprod_bracket K O F h1 h10 D hD _ _ l2 u2 l2 u2 b2 b2 s2 0 l4 u4 h5
  rw [len4] at b4
  exact dec_list_bracket K O F h1 h10 D hD 0 _ l4 u4 lo uo b4 c7

/-- the cone check: u_m · 2^{16m} ≤ (m+1) · D -/
def checkCone (D : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | m, u :: us => Nat.ble (u * 2 ^ (16 * m)) ((m + 1) * D) && checkCone D (m + 1) us

/-- **Upper brackets passing the cone check put the list in Cone(1/16).** -/
theorem cone_of_check (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (D : Nat) (hD : 1 ≤ D) :
    ∀ (m : Nat) (x : List R) (l u : List Nat), Brk K O (cN K D) x l u → checkCone D m u = true →
      ConeBound.Bd K O (pwR K h 4) m x
  | _, [], [], [], _, _ => trivial
  | m, y :: x, l :: ls, u :: us, hb, hc => by
    refine ⟨⟨hb.1.1, ?_⟩, cone_of_check h1 h10 h hh h0 D hD (m + 1) x ls us hb.2 (and_true_r hc)⟩
    have c := Nat.le_of_ble_eq_true (and_true_l hc)
    have Dp := SU2CharExp.pos_of_ge_one K O h1 h10 D hD
    have two_eq : cN K 2 = SU2Strong4D.two K := by
      show K.add K.one (K.add K.one K.zero) = K.add K.one K.one; rw [DetChain.add_zero']
    have g := SU2CharExp.cN_mono K O h1 _ _ c
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, cN_pow, two_eq] at g
    -- y D 2^{16m} ≤ u 2^{16m} ≤ (m+1) D
    have pw0 : O.le K.zero (pwR K (SU2Strong4D.two K) (16 * m)) :=
      AreaLower.pw_nn K O _ (by have := O.add_le_add _ _ _ _ h1 h1; rw [K.zero_add] at this; exact this) h1 _
    have a1 := O.mul_le_mul_right _ _ _ hb.1.2.2 pw0
    have a2 := O.le_trans _ _ _ a1 g
    have e : K.mul (K.mul y (cN K D)) (pwR K (SU2Strong4D.two K) (16 * m))
        = K.mul (K.mul y (pwR K (SU2Strong4D.two K) (16 * m))) (cN K D) := by lib_ring
    rw [e] at a2
    have a3 := O.pos_cancel _ _ _ Dp.1 Dp.2 a2
    -- multiply by h^{16m}: y ≤ (m+1) h^{16m}
    have hp := AreaLower.pw_nn K O h h0 h1 (16 * m)
    have a4 := O.mul_le_mul_right _ _ _ a3 hp
    have th : K.mul (SU2Strong4D.two K) h = K.one := by
      show K.mul (K.add K.one K.one) h = K.one; rw [DetChain.right_distrib, K.one_mul, hh]
    have e2 : K.mul (K.mul y (pwR K (SU2Strong4D.two K) (16 * m))) (pwR K h (16 * m)) = y := by
      rw [K.mul_assoc, ← GKS2.pwR_mul, th, SU2Strong4D.pw_one, K.mul_comm, K.one_mul]
    rw [e2] at a4
    rw [Migdal.pw_pw, show 4 * (4 * m) = 16 * m by lib_nat]
    exact a4
  | _, [], [], _ :: _, h, _ => h.elim
  | _, [], _ :: _, _, h, _ => h.elim
  | _, _ :: _, [], _, h, _ => h.elim
  | _, _ :: _, _ :: _, [], h, _ => h.elim

structure StepData where
  l2 : List Nat
  u2 : List Nat
  l4 : List Nat
  u4 : List Nat
  lo : List Nat
  uo : List Nat

def checkChain (D L : Nat) : List Nat → List Nat → List StepData → Bool
  | _, ua, [] => checkCone D 1 ua.tail
  | la, ua, s :: ss => checkStep D L la ua s.l2 s.u2 s.l4 s.u4 s.lo s.uo && checkChain D L s.lo s.uo ss

theorem mkIt_shift (L : Nat) (a : List R) : ∀ k, MigdalCone.mkIt K O F L a (k + 1)
    = MigdalCone.mkIt K O F L (MigdalCone.mk K O F L a).tail k
  | 0 => rfl
  | k + 1 => by
    show (MigdalCone.mk K O F L (MigdalCone.mkIt K O F L a (k + 1))).tail = (MigdalCone.mk K O F L (MigdalCone.mkIt K O F L _ k)).tail
    rw [mkIt_shift L a k]

theorem brk_nn (E : R) : ∀ (x : List R) (l u : List Nat), Brk K O E x l u → ∀ y, memL y x → O.le K.zero y
  | [], [], [], _, _, h => h.elim
  | z :: x, _ :: l, _ :: u, hb, y, hy => by
    cases hy with
    | inl e => rw [e]; exact hb.1.1
    | inr h => exact brk_nn E x l u hb.2 y h
  | [], [], _ :: _, h, _, _ => h.elim
  | [], _ :: _, _, h, _, _ => h.elim
  | _ :: _, [], _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _ => h.elim

/-- **Soundness of the chain certificate:** a passing chain check from a bracket of the start puts the k-th Migdal
  iterate (k = number of steps in the certificate) in Cone(1/16). -/
theorem chain_sound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (D L : Nat) (hD : 1 ≤ D) :
    ∀ (ss : List StepData) (a : List R) (la ua : List Nat), Brk K O (cN K D) (K.one :: a) la ua →
      checkChain D L la ua ss = true → ConeBound.Bd K O (pwR K h 4) 0 (K.one :: MigdalCone.mkIt K O F L a ss.length)
  | [], a, la, ua, hb, hc => by
    cases la with
    | nil => cases ua with
      | nil => exact hb.elim
      | cons _ _ => exact hb.elim
    | cons l la =>
      cases ua with
      | nil => exact hb.elim
      | cons u ua =>
        refine ⟨⟨h1, ?_⟩, cone_of_check K O h1 h10 h hh h0 D hD 1 a la ua hb.2 hc⟩
        show O.le K.one (K.mul (cN K 1) K.one)
        rw [SU2CharExp.cN_one, K.one_mul]; exact O.le_refl _
  | s :: ss, a, la, ua, hb, hc => by
    have st := step_bracket K O F h1 h10 D L hD a la ua s.l2 s.u2 s.l4 s.u4 s.lo s.uo hb (and_true_l hc)
    have hann : ∀ x, memL x a → O.le K.zero x := fun x hx => brk_nn K O _ _ _ _ hb x (Or.inr hx)
    rw [MigdalCone.mk_head_nn K O F h1 h10 a hann L] at st
    have ih := chain_sound h1 h10 h hh h0 D L hD ss _ s.lo s.uo st (and_true_r hc)
    show ConeBound.Bd K O (pwR K h 4) 0 (K.one :: MigdalCone.mkIt K O F L a (ss.length + 1))
    rw [mkIt_shift]
    exact ih

/-! ### exact leading entry (the normalised coefficient A₀ = 1) -/

theorem brk_head (D : Nat) (h1 : O.le K.zero K.one) (x : List R) (l u : List Nat) (hb : Brk K O (cN K D) x l u) :
    Brk K O (cN K D) (K.one :: x) (D :: l) (D :: u) := by
  refine ⟨⟨h1, ?_, ?_⟩, hb⟩ <;> (rw [K.one_mul]; exact O.le_refl _)

/-- step data with exact head D (only the tails are stored) -/
structure StepT where
  l2 : List Nat
  u2 : List Nat
  l4 : List Nat
  u4 : List Nat
  lo : List Nat
  uo : List Nat

def checkStepT (D L : Nat) (la ua : List Nat) (s : StepT) : Bool :=
  Nat.ble 1 (cgcN (D :: la) (D :: la) 0) && checkQ (D :: la) (D :: ua) (D :: la) (D :: ua) D 1 s.l2 s.u2 &&
  Nat.beq s.l2.length L && Nat.ble 1 (cgcN (D :: s.l2) (D :: s.l2) 0) &&
  checkQ (D :: s.l2) (D :: s.u2) (D :: s.l2) (D :: s.u2) D 1 s.l4 s.u4 && Nat.beq s.l4.length L &&
  checkD D 1 s.l4 s.u4 s.lo s.uo

theorem step_bracketT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D L : Nat) (hD : 1 ≤ D)
    (a : List R) (la ua : List Nat) (ha : Brk K O (cN K D) a la ua) (s : StepT)
    (hc : checkStepT D L la ua s = true) :
    ∃ t, MigdalCone.mk K O F L a = K.one :: t ∧ Brk K O (cN K D) t s.lo s.uo := by
  have c6 := and_true_l hc; have c7 := and_true_r hc
  have c5 := and_true_l c6; have h6 := and_true_r c6
  have c4 := and_true_l c5; have h5 := and_true_r c5
  have c3 := and_true_l c4; have h4 := and_true_r c4
  have c2 := and_true_l c3; have h3 := and_true_r c3
  have c1 := and_true_l c2; have h2 := and_true_r c2
  have hb := brk_head K O D h1 a la ua ha
  have hann : ∀ x, memL x a → O.le K.zero x := fun x hx => brk_nn K O _ _ _ _ ha x hx
  have len2 : s.l2.length = L := Nat.eq_of_beq_eq_true h3
  have len4 : s.l4.length = L := Nat.eq_of_beq_eq_true h6
  -- P2 = 1 :: t2
  let f2 := fun n => K.mul (MigdalCone.cgc K (K.one :: a) (K.one :: a) n) (F.inv (MigdalCone.cgc K (K.one :: a) (K.one :: a) 0))
  have b2 := nprod_bracket K O F h1 h10 D hD _ _ _ _ _ _ hb hb (Nat.le_of_ble_eq_true c1) 1 s.l2 s.u2 h2
  rw [len2] at b2
  have e2 : MigdalCone.nprod K O F (K.one :: a) (K.one :: a) (L + 1) = K.one :: MigdalCone.lmap f2 1 L :=
    MigdalCone.nprod_head K O F h1 h10 a a hann hann L
  have hb2 := brk_head K O D h1 _ _ _ b2
  have t2nn : ∀ x, memL x (MigdalCone.lmap f2 1 L) → O.le K.zero x := fun x hx => brk_nn K O _ _ _ _ b2 x hx
  let f4 := fun n => K.mul (MigdalCone.cgc K (K.one :: MigdalCone.lmap f2 1 L) (K.one :: MigdalCone.lmap f2 1 L) n)
    (F.inv (MigdalCone.cgc K (K.one :: MigdalCone.lmap f2 1 L) (K.one :: MigdalCone.lmap f2 1 L) 0))
  have b4 := nprod_bracket K O F h1 h10 D hD _ _ _ _ _ _ hb2 hb2 (Nat.le_of_ble_eq_true h4) 1 s.l4 s.u4 h5
  rw [len4] at b4
  have e4 : MigdalCone.nprod K O F (K.one :: MigdalCone.lmap f2 1 L) (K.one :: MigdalCone.lmap f2 1 L) (L + 1)
      = K.one :: MigdalCone.lmap f4 1 L := MigdalCone.nprod_head K O F h1 h10 _ _ t2nn t2nn L
  have bo := dec_list_bracket K O F h1 h10 D hD 1 _ s.l4 s.u4 s.lo s.uo b4 c7
  refine ⟨MigdalCone.decM K O F 1 (MigdalCone.lmap f4 1 L), ?_, bo⟩
  show MigdalCone.decM K O F 0 (MigdalCone.nprod K O F (MigdalCone.nprod K O F (K.one :: a) (K.one :: a) (L + 1))
    (MigdalCone.nprod K O F (K.one :: a) (K.one :: a) (L + 1)) (L + 1)) = _
  rw [e2, e4, MigdalCone.decM_head K O F h10]

def checkChainT (D L : Nat) : List Nat → List Nat → List StepT → Bool
  | _, ua, [] => checkCone D 1 ua
  | la, ua, s :: ss => checkStepT D L la ua s && checkChainT D L s.lo s.uo ss

theorem chain_soundT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (D L : Nat) (hD : 1 ≤ D) :
    ∀ (ss : List StepT) (a : List R) (la ua : List Nat), Brk K O (cN K D) a la ua →
      checkChainT D L la ua ss = true → ConeBound.Bd K O (pwR K h 4) 0 (K.one :: MigdalCone.mkIt K O F L a ss.length)
  | [], a, la, ua, hb, hc => by
    refine ⟨⟨h1, ?_⟩, cone_of_check K O h1 h10 h hh h0 D hD 1 a la ua hb hc⟩
    show O.le K.one (K.mul (cN K 1) K.one)
    rw [SU2CharExp.cN_one, K.one_mul]; exact O.le_refl _
  | s :: ss, a, la, ua, hb, hc => by
    obtain ⟨t, et, bt⟩ := step_bracketT K O F h1 h10 D L hD a la ua hb s (and_true_l hc)
    have ih := chain_soundT h1 h10 h hh h0 D L hD ss t s.lo s.uo bt (and_true_r hc)
    show ConeBound.Bd K O (pwR K h 4) 0 (K.one :: MigdalCone.mkIt K O F L a (ss.length + 1))
    rw [mkIt_shift, et]
    exact ih

end CertSound

#print axioms CertSound.dot_bracket
#print axioms CertSound.quot_bracket
#print axioms CertSound.dec_bracket
#print axioms CertSound.cgc_bracket
#print axioms CertSound.nprod_bracket
#print axioms CertSound.dec_list_bracket
#print axioms CertSound.step_bracket
#print axioms CertSound.cone_of_check
#print axioms CertSound.chain_sound
#print axioms CertSound.chain_soundT
