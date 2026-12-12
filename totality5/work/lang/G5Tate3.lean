/-
  lang/G5Tate3 — T43, cycle 366: 3 | #E(𝔽_p) for every curve y² + axy + by = x³ with b ≠ 0, a³ ≠ 27b (G5, order 3).

  The point T = (0, 0) has order 3 (Tate normal form); translation by T is
      τ(x, y) = (−by/x², −b²y/x³)  (x ≠ 0),   (0, 0) ↦ (0, −b) ↦ O ↦ (0, 0),
  with τ²(x, y) = (bx/y, −bx³/y²) and τ³ = id; a fixed point forces b²(a³ − 27b) = 0.
    one_min3, m3_rot, orbit3g   orbit counting for an order-3 map on any listed type with an injective code
    on3, step2, step3, tau3     the translation and τ³ = id on {O} ∪ 𝔽_p²
    fixed_alg3, onT_fix, onT_tau
    g5                          1 + #{(x, y) : y² + axy + by = x³} = 3k
  Certificates from the std-lib Python reduction. Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.G4Count

namespace G5Tate3

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map Pairs Orbit5
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

def m3 (a b c : Nat) : Nat := mn a (mn b c)

theorem m3_mem (a b c : Nat) : m3 a b c = a ∨ m3 a b c = b ∨ m3 a b c = c := by
  unfold m3
  rcases mn_or a (mn b c) with h | h
  · exact Or.inl h
  rw [h]
  rcases mn_or b c with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem m3_le (a b c : Nat) : m3 a b c ≤ a ∧ m3 a b c ≤ b ∧ m3 a b c ≤ c :=
  ⟨mn_le_l _ _, Nat.le_trans (mn_le_r _ _) (mn_le_l _ _), Nat.le_trans (mn_le_r _ _) (mn_le_r _ _)⟩

theorem m3_rot (a b c : Nat) : m3 b c a = m3 a b c := by
  have l1 := m3_le a b c
  have l2 := m3_le b c a
  apply Nat.le_antisymm
  · rcases m3_mem a b c with h | h | h <;> rw [h]
    · exact l2.2.2
    · exact l2.1
    · exact l2.2.1
  · rcases m3_mem b c a with h | h | h <;> rw [h]
    · exact l1.2.1
    · exact l1.2.2
    · exact l1.1

theorem one_min3 (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    eqI a (m3 a b c) + eqI b (m3 a b c) + eqI c (m3 a b c) = 1 := by
  unfold eqI
  rcases m3_mem a b c with h | h | h <;> rw [h]
  · rw [ite_pos' _ _ rfl, ite_neg' _ _ (fun e' => hab e'.symm), ite_neg' _ _ (fun e' => hac e'.symm)]; rfl
  · rw [ite_neg' _ _ hab, ite_pos' _ _ rfl, ite_neg' _ _ (fun e' => hbc e'.symm)]; rfl
  · rw [ite_neg' _ _ hac, ite_neg' _ _ hbc, ite_pos' _ _ rfl]; rfl

section General
variable {G : Type} [DecidableEq G]

/-- **Orbits of an order-3 map** on any completely listed type with an injective code. -/
theorem orbit3g (els : List G) (hc : Complete LibInt.intR els) (code : G → Nat) (hinj : ∀ u v, code u = code v → u = v)
    (sg : G → G) (h3 : ∀ x, sg (sg (sg (x))) = x) (H : G → Int) (hH : ∀ x, H (sg x) = H x) (hfix : ∀ x, sg x = x → H x = 0) :
    sumK LibInt.intR H els = 3 * sumK LibInt.intR (fun x => H x * eqI (code x) (m3 (code x) (code (sg (x))) (code (sg (sg (x)))))) els := by
  let Ls : G → Int := fun x => eqI (code x) (m3 (code x) (code (sg (x))) (code (sg (sg (x)))))
  have hpt : ∀ x, H x = H x * Ls x + H x * Ls (sg (x)) + H x * Ls (sg (sg (x))) := fun x => by
    by_cases hx : sg x = x
    · rw [hfix x hx]; lib_int
    · have ne : ∀ u v : G, u ≠ v → code u ≠ code v := fun u v h e => h (hinj u v e)
      have d01 : sg (x) ≠ x := hx
      have d02 : sg (sg (x)) ≠ x := fun e => hx (by
        calc sg (x) = sg (sg (sg (sg (x)))) := by rw [h3]
          _ = x := by rw [e, e])
      have d12 : sg (sg (x)) ≠ sg (x) := fun e => hx (by
        calc sg (x) = sg (sg (x)) := e.symm
          _ = sg (sg (sg (x))) := congrArg sg e.symm
          _ = x := h3 x)
      have hm := one_min3 (code x) (code (sg (x))) (code (sg (sg (x))))
        (ne _ _ (fun e => d01 e.symm)) (ne _ _ (fun e => d02 e.symm)) (ne _ _ (fun e => d12 e.symm))
      have r1 : Ls (sg (x)) = eqI (code (sg (x))) (m3 (code x) (code (sg (x))) (code (sg (sg (x))))) := by
        show eqI _ (m3 _ _ (code (sg (sg (sg (x)))))) = _; rw [h3, m3_rot]
      have r2 : Ls (sg (sg (x))) = eqI (code (sg (sg (x)))) (m3 (code x) (code (sg (x))) (code (sg (sg (x))))) := by
        show eqI _ (m3 _ (code (sg (sg (sg (x))))) (code (sg (sg (sg (sg (x))))))) = _; rw [h3, m3_rot, m3_rot]
      rw [r1, r2]
      show H x = H x * eqI (code x) _ + _ + _
      generalize m3 (code x) (code (sg (x))) (code (sg (sg (x)))) = μ at hm ⊢
      generalize eqI (code x) μ = u0 at hm ⊢; generalize eqI (code (sg (x))) μ = u1 at hm ⊢
      generalize eqI (code (sg (sg (x)))) μ = u2 at hm ⊢
      calc H x = H x * (u0 + u1 + u2) := by rw [hm]; lib_int
        _ = _ := by lib_int
  have q1 : sumK LibInt.intR (fun x => H x * Ls (sg (x))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (x)) (fun x => sg (sg (x))) (fun x => h3 x) (fun y => by show sg (sg (sg y)) = y; exact h3 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (x)) = H (sg (x)) * Ls (sg (x)); rw [hH]) _
  have q2 : sumK LibInt.intR (fun x => H x * Ls (sg (sg (x)))) els = sumK LibInt.intR (fun x => H x * Ls x) els := by
    refine Eq.trans ?_ (FiniteRecChain.reindex LibInt.intR els hc (fun x => sg (sg (x))) (fun x => sg (x)) (fun x => h3 x) (fun y => by show sg (sg (sg y)) = y; exact h3 y) (fun y => H y * Ls y))
    exact sumK_ext LibInt.intR _ _ (fun x => by show H x * Ls (sg (sg (x))) = H (sg (sg (x))) * Ls (sg (sg (x))); rw [hH, hH]) _
  rw [sumK_ext LibInt.intR _ _ hpt, QuadDiagonal.sI_add, QuadDiagonal.sI_add, q1, q2]
  generalize sumK LibInt.intR (fun x => H x * Ls x) els = T
  lib_int

end General

def cT (a b x y : Zp (2 * m + 1 + 1)) : Prop := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).mul b y) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)

def tx3 (_a b x y : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))))
def ty3 (_a b x y : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)))))

/-- **P + T stays on the curve.** -/
theorem on3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : cT m a b (tx3 m a b x y) (ty3 m a b x y) := by
  unfold tx3 ty3
  show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))))))) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))))))))) ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x))))))) = _
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  unfold cT at hc
  generalize iv m x = i at ei ⊢
  have gix : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have gcv : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (x) (y)))) ((ring (2 * m + 1 + 1)).mul (b) (y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x)))) = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  calc (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i)))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i))))))) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i))))))))) ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i))))))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i))))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i (y))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y (y)))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y (x))))))))) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x (x)))))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i (y)))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (x) (y)))) ((ring (2 * m + 1 + 1)).mul (b) (y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x)))))) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i)))))) := by rw [gix, gcv]; lib_ring

theorem mul1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (hy : y ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul (tx3 m a b x y) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (iv m y) (iv m b)))) = (ring (2 * m + 1 + 1)).one := by
  unfold tx3
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  have ej : (ring (2 * m + 1 + 1)).mul (iv m y) y = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr y hy
  have ec : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
  unfold cT at hc
  generalize iv m x = i at ei ⊢
  generalize iv m y = j at ej ⊢
  generalize iv m b = c at ec ⊢
  have gix : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have gjy : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ej]; lib_ring
  have gcb : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ec]; lib_ring
  have gcv : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (x) (y)))) ((ring (2 * m + 1 + 1)).mul (b) (y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x)))) = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (i))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (j) (c)))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j (y)))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y (x))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul c (b)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).one := by rw [gix, gjy, gcb]; lib_ring

/-- **τ²P = (bx/y, −bx³/y²).** -/
theorem step2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (hy : y ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : tx3 m a b (tx3 m a b x y) (ty3 m a b x y) = (ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (x) (iv m y)) ∧ ty3 m a b (tx3 m a b x y) (ty3 m a b x y) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (iv m y) (iv m y)))) := by
  have hX := iv_eq m hpr _ _ (mul1 m hpr a b x y hc hx hy hb)
  rw [show tx3 m a b (tx3 m a b x y) (ty3 m a b x y) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul (ty3 m a b x y) ((ring (2 * m + 1 + 1)).mul (iv m (tx3 m a b x y)) (iv m (tx3 m a b x y))))) from rfl,
    show ty3 m a b (tx3 m a b x y) (ty3 m a b x y) = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).mul (ty3 m a b x y) ((ring (2 * m + 1 + 1)).mul (iv m (tx3 m a b x y)) ((ring (2 * m + 1 + 1)).mul (iv m (tx3 m a b x y)) (iv m (tx3 m a b x y)))))) from rfl, hX]
  unfold ty3
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  have ej : (ring (2 * m + 1 + 1)).mul (iv m y) y = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr y hy
  have ec : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
  unfold cT at hc
  generalize iv m x = i at ei ⊢
  generalize iv m y = j at ej ⊢
  generalize iv m b = c at ec ⊢
  have gix : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have gjy : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ej]; lib_ring
  have gcb : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ec]; lib_ring
  have gcv : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (x) (y)))) ((ring (2 * m + 1 + 1)).mul (b) (y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x)))) = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  constructor
  · calc (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i)))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (j) (c)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (j) (c))))))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (x) (j))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul y (x))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x (x))))))))))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j (x))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j (x))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j (x)))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (x) (j)) := by rw [gix, gjy, gcb]; lib_ring
  · calc (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) ((ring (2 * m + 1 + 1)).mul (i) (i)))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (j) (c)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (j) (c)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) (x)) ((ring (2 * m + 1 + 1)).mul (j) (c)))))))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (j) (j))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))))))))))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))))))))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x (x))))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (j) (j)))) := by rw [gix, gjy, gcb]; lib_ring

theorem mul2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (hy : y ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (x) (iv m y))) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m b))) = (ring (2 * m + 1 + 1)).one := by
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  have ej : (ring (2 * m + 1 + 1)).mul (iv m y) y = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr y hy
  have ec : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
  unfold cT at hc
  generalize iv m x = i at ei ⊢
  generalize iv m y = j at ej ⊢
  generalize iv m b = c at ec ⊢
  have gix : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have gjy : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ej]; lib_ring
  have gcb : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ec]; lib_ring
  have gcv : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (x) (y)))) ((ring (2 * m + 1 + 1)).mul (b) (y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x)))) = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (x) (j))) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (c))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j (y)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul c (b)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).one := by rw [gix, gjy, gcb]; lib_ring

/-- **τ³P = P.** -/
theorem step3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) (hy : y ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : tx3 m a b ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (x) (iv m y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (iv m y) (iv m y))))) = x ∧ ty3 m a b ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul (x) (iv m y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (iv m y) (iv m y))))) = y := by
  have hX := iv_eq m hpr _ _ (mul2 m hpr a b x y hc hx hy hb)
  unfold tx3 ty3
  rw [hX]
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  have ej : (ring (2 * m + 1 + 1)).mul (iv m y) y = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr y hy
  have ec : (ring (2 * m + 1 + 1)).mul (iv m b) b = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr b hb
  unfold cT at hc
  generalize iv m x = i at ei ⊢
  generalize iv m y = j at ej ⊢
  generalize iv m b = c at ec ⊢
  have gix : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have gjy : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ej]; lib_ring
  have gcb : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by rw [ec]; lib_ring
  have gcv : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (y) (y)) ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (x) (y)))) ((ring (2 * m + 1 + 1)).mul (b) (y))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x)))) = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
  constructor
  · calc (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (j) (j))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (c))) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (c)))))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y (x))))))))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x (x)))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b (x))))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul y (x)))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (x) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b (x)))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) := by lib_ring
      _ = x := by rw [gix, gjy, gcb]; lib_ring
  · calc (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (b) (b)) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul (b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (x) ((ring (2 * m + 1 + 1)).mul (x) (x))) ((ring (2 * m + 1 + 1)).mul (j) (j))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (c))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (c))) ((ring (2 * m + 1 + 1)).mul (y) ((ring (2 * m + 1 + 1)).mul (i) (c))))))) = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y (y))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y (x))))))))))))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul x (x))))))))))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (i) (x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b (y))))))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul j ((ring (2 * m + 1 + 1)).mul y (y)))))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (j) (y)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (y) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b (y))) ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul c ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul b (y))))))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (c) (b)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)))) := by lib_ring
      _ = y := by rw [gix, gjy, gcb]; lib_ring

def tau (a b : Zp (2 * m + 1 + 1)) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))
  | none => some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)
  | some p => if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.2 p.2) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul p.1 p.2))) ((ring (2 * m + 1 + 1)).mul b p.2) = (ring (2 * m + 1 + 1)).mul p.1 ((ring (2 * m + 1 + 1)).mul p.1 p.1) then
      (if p.1 = (ring (2 * m + 1 + 1)).zero then (if p.2 = (ring (2 * m + 1 + 1)).zero then some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).neg b) else none) else some (tx3 m a b p.1 p.2, ty3 m a b p.1 p.2))
    else some p

theorem tau_some (a b x y : Zp (2 * m + 1 + 1)) : tau m a b (some (x, y)) =
    if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).mul b y) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x) then
      (if x = (ring (2 * m + 1 + 1)).zero then (if y = (ring (2 * m + 1 + 1)).zero then some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).neg b) else none) else some (tx3 m a b x y, ty3 m a b x y))
    else some (x, y) := rfl

theorem tau_gen (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : tau m a b (some (x, y)) = some (tx3 m a b x y, ty3 m a b x y) := by
  unfold cT at hc
  rw [tau_some, ite_pos' _ _ hc, ite_neg' _ _ hx]

theorem tau_off (a b x y : Zp (2 * m + 1 + 1)) (hc : ¬ cT m a b x y) : tau m a b (some (x, y)) = some (x, y) := by
  unfold cT at hc
  rw [tau_some, ite_neg' _ _ hc]

theorem tau_T (a b : Zp (2 * m + 1 + 1)) : tau m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).neg b) := by
  rw [tau_some, ite_pos' _ _ (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero))) ((ring (2 * m + 1 + 1)).mul b (ring (2 * m + 1 + 1)).zero) = (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) by lib_ring),
    ite_pos' _ _ rfl, ite_pos' _ _ rfl]

theorem tau_2T (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) : tau m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).neg b)) = none := by
  rw [tau_some, ite_pos' _ _ (show (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg b) ((ring (2 * m + 1 + 1)).neg b)) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg b)))) ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).neg b)) = (ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).zero) by lib_ring),
    ite_pos' _ _ rfl, ite_neg' _ _ (neg_ne m _ hb)]

theorem gen_y (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : y ≠ (ring (2 * m + 1 + 1)).zero := fun e => hx (by
  unfold cT at hc; rw [e] at hc
  rcases mul_eq_zero m hpr _ _ (show (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x) = (ring (2 * m + 1 + 1)).zero by rw [← hc]; lib_ring) with h | h
  · exact h
  · rcases mul_eq_zero m hpr _ _ h with h' | h'
    · exact h'
    · exact h')

theorem tau_gen3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) :
    tau m a b (tau m a b (tau m a b (some (x, y)))) = some (x, y) := by
  have hy := gen_y m hpr a b x y hc hx
  have ix := iv_nz m hpr x hx
  have iy := iv_nz m hpr y hy
  have c1 := on3 m hpr a b x y hc hx
  have n1 : tx3 m a b x y ≠ (ring (2 * m + 1 + 1)).zero := neg_ne m _ (mul_ne m hpr _ _ hb (mul_ne m hpr _ _ hy (mul_ne m hpr _ _ ix ix)))
  have s2 := step2 m hpr a b x y hc hx hy hb
  have c2 := on3 m hpr a b _ _ c1 n1
  rw [s2.1, s2.2] at c2
  have n2 := mul_ne m hpr _ _ hb (mul_ne m hpr _ _ hx iy)
  have s3 := step3 m hpr a b x y hc hx hy hb
  rw [tau_gen m a b x y hc hx, tau_gen m a b _ _ c1 n1, s2.1, s2.2, tau_gen m a b _ _ c2 n2, s3.1, s3.2]

theorem y_tors3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b y : Zp (2 * m + 1 + 1)) (h : (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y b) = (ring (2 * m + 1 + 1)).zero) :
    y = (ring (2 * m + 1 + 1)).zero ∨ y = (ring (2 * m + 1 + 1)).neg b := by
  rcases mul_eq_zero m hpr _ _ h with e | e
  · exact Or.inl e
  · exact Or.inr (by calc y = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add y b) ((ring (2 * m + 1 + 1)).neg b) := by lib_ring
      _ = _ := by rw [e]; lib_ring)

/-- **τ³ = id** on {O} ∪ 𝔽_p². -/
theorem tau3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) :
    tau m a b (tau m a b (tau m a b P)) = P := by
  cases P with
  | none => show tau m a b (tau m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero))) = none; rw [tau_T, tau_2T m a b hb]
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).mul b y) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)
    · by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · have hy : (ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y b) = (ring (2 * m + 1 + 1)).zero := by
          rw [h0] at hc
          calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul (ring (2 * m + 1 + 1)).zero y))) ((ring (2 * m + 1 + 1)).mul b y) := by lib_ring
            _ = (ring (2 * m + 1 + 1)).zero := by rw [hc]; lib_ring
        rw [h0]
        rcases y_tors3 m hpr b y hy with e | e <;> rw [e]
        · rw [tau_T, tau_2T m a b hb]; rfl
        · rw [tau_2T m a b hb]; show tau m a b (some ((ring (2 * m + 1 + 1)).zero, (ring (2 * m + 1 + 1)).zero)) = _; rw [tau_T]
      · exact tau_gen3 m hpr a b x y hb hc h0
    · rw [tau_off m a b x y hc, tau_off m a b x y hc, tau_off m a b x y hc]

def d27 (a b : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))))))))))))))))))))))))))) b))

/-- a fixed point with x ≠ 0 forces b²(a³ − 27b) = 0. -/
theorem fixed_alg3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b x y : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hc : cT m a b x y) (hx : x ≠ (ring (2 * m + 1 + 1)).zero)
    (fx : tx3 m a b x y = x) (fy : ty3 m a b x y = y) : d27 m a b = (ring (2 * m + 1 + 1)).zero := by
  have hy := gen_y m hpr a b x y hc hx
  have ei : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  unfold tx3 at fx; unfold ty3 at fy; unfold cT at hc
  generalize iv m x = i at ei fx fy
  have gi : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).zero := by rw [ei]; lib_ring
  have gX : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i)))) ((ring (2 * m + 1 + 1)).neg x) = (ring (2 * m + 1 + 1)).zero := by rw [fx]; lib_ring
  have gY : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))))) ((ring (2 * m + 1 + 1)).neg y) = (ring (2 * m + 1 + 1)).zero := by rw [fy]; lib_ring
  have g1 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b y) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i i)))) ((ring (2 * m + 1 + 1)).neg x))))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i x) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [gX, gi]; lib_ring
  have g2 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b y) ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg y)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).mul i ((ring (2 * m + 1 + 1)).mul i i))))) ((ring (2 * m + 1 + 1)).neg y))))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) y) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).mul i x)) ((ring (2 * m + 1 + 1)).mul i x)) (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul i x) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))))))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b y)))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [gY, gi, g1]; lib_ring
  have hyb : y = b := by
    rcases mul_eq_zero m hpr _ _ g2 with h | h
    · exact absurd h (mul_ne m hpr _ _ hb hy)
    · calc y = (ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg y))) := by lib_ring
        _ = b := by rw [h]; lib_ring
  rw [hyb] at g1 hc
  have g3 : (ring (2 * m + 1 + 1)).mul b ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) b)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul b b) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x b))) ((ring (2 * m + 1 + 1)).mul b b)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b b))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [hc, g1]; lib_ring
  have g4 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) b) = (ring (2 * m + 1 + 1)).zero := by
    rcases mul_eq_zero m hpr _ _ g3 with h | h
    · exact absurd h hb
    · exact h
  have g5 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul b b) (d27 m a b) = (ring (2 * m + 1 + 1)).zero := by
    unfold d27
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul a a)) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)) ((ring (2 * m + 1 + 1)).mul b b)))
          ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) b))
            ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a x) ((ring (2 * m + 1 + 1)).mul a x)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul a x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) b)))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) b) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).one))) b))))) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [g1, g4]; lib_ring
  rcases mul_eq_zero m hpr _ _ g5 with h | h
  · exact absurd h (mul_ne m hpr _ _ hb hb)
  · exact h

def onT (a b : Zp (2 * m + 1 + 1)) : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) → Int
  | none => 1
  | some p => if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul p.2 p.2) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul p.1 p.2))) ((ring (2 * m + 1 + 1)).mul b p.2) = (ring (2 * m + 1 + 1)).mul p.1 ((ring (2 * m + 1 + 1)).mul p.1 p.1) then 1 else 0

theorem onT_on (a b x y : Zp (2 * m + 1 + 1)) (hc : cT m a b x y) : onT m a b (some (x, y)) = 1 := by
  unfold cT at hc; show (if _ then _ else _) = _; rw [ite_pos' _ _ hc]

theorem onT_off (a b x y : Zp (2 * m + 1 + 1)) (hc : ¬ cT m a b x y) : onT m a b (some (x, y)) = 0 := by
  unfold cT at hc; show (if _ then _ else _) = _; rw [ite_neg' _ _ hc]

theorem onT_tau (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) : onT m a b (tau m a b P) = onT m a b P := by
  cases P with
  | none => exact onT_on m a b _ _ (by unfold cT; lib_ring)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).mul b y) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)
    · rw [onT_on m a b x y hc]
      by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [tau_some, ite_pos' _ _ hc, ite_pos' _ _ h0]
        by_cases hy : y = (ring (2 * m + 1 + 1)).zero
        · rw [ite_pos' _ _ hy]; exact onT_on m a b _ _ (by unfold cT; lib_ring)
        · rw [ite_neg' _ _ hy]; rfl
      · rw [tau_gen m a b x y hc h0]; exact onT_on m a b _ _ (on3 m hpr a b x y hc h0)
    · rw [tau_off m a b x y hc]

theorem onT_fix (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hd : d27 m a b ≠ (ring (2 * m + 1 + 1)).zero)
    (P : Option (Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1))) (h : tau m a b P = P) : onT m a b P = 0 := by
  cases P with
  | none => exact absurd h (fun e => by cases e)
  | some p =>
    obtain ⟨x, y⟩ := p
    by_cases hc : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul y y) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul x y))) ((ring (2 * m + 1 + 1)).mul b y) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul x x)
    · exfalso
      by_cases h0 : x = (ring (2 * m + 1 + 1)).zero
      · rw [tau_some, ite_pos' _ _ hc, ite_pos' _ _ h0] at h
        by_cases hy : y = (ring (2 * m + 1 + 1)).zero
        · rw [ite_pos' _ _ hy] at h
          exact neg_ne m b hb ((congrArg Prod.snd (Option.some.inj h)).trans hy)
        · rw [ite_neg' _ _ hy] at h
          cases h
      · rw [tau_gen m a b x y hc h0] at h
        have e' := Option.some.inj h
        exact hd (fixed_alg3 m hpr a b x y hb hc h0 (congrArg Prod.fst e') (congrArg Prod.snd e'))
    · exact onT_off m a b x y hc

def cnt3 (a b : Zp (2 * m + 1 + 1)) (q : Zp (2 * m + 1 + 1) × Zp (2 * m + 1 + 1)) : Int :=
  if (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul q.2 q.2) ((ring (2 * m + 1 + 1)).mul a ((ring (2 * m + 1 + 1)).mul q.1 q.2))) ((ring (2 * m + 1 + 1)).mul b q.2) = (ring (2 * m + 1 + 1)).mul q.1 ((ring (2 * m + 1 + 1)).mul q.1 q.1) then 1 else 0

/-- **G5 (order 3): 3 | 1 + #E_aff(𝔽_p)** for y² + axy + by = x³, b ≠ 0, a³ ≠ 27b. -/
theorem g5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hd : d27 m a b ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt3 m a b) (pL m) = 3 * k := by
  have e : sumK LibInt.intR (onT m a b) (ptsL m) = 1 + sumK LibInt.intR (cnt3 m a b) (pL m) := by
    show LibInt.intR.add 1 (sumK LibInt.intR (onT m a b) ((pL m).map some)) = _
    rw [sum_map]; rfl
  rw [← e]
  exact ⟨_, orbit3g (ptsL m) (complete_pts m) (code m) (code_inj m) (tau m a b) (tau3 m hpr a b hb) (onT m a b) (onT_tau m hpr a b) (onT_fix m hpr a b hb hd)⟩

end G5Tate3

#print axioms G5Tate3.m3_mem
#print axioms G5Tate3.m3_le
#print axioms G5Tate3.m3_rot
#print axioms G5Tate3.one_min3
#print axioms G5Tate3.orbit3g
#print axioms G5Tate3.on3
#print axioms G5Tate3.mul1
#print axioms G5Tate3.step2
#print axioms G5Tate3.mul2
#print axioms G5Tate3.step3
#print axioms G5Tate3.tau_some
#print axioms G5Tate3.tau_gen
#print axioms G5Tate3.tau_off
#print axioms G5Tate3.tau_T
#print axioms G5Tate3.tau_2T
#print axioms G5Tate3.gen_y
#print axioms G5Tate3.tau_gen3
#print axioms G5Tate3.y_tors3
#print axioms G5Tate3.tau3
#print axioms G5Tate3.fixed_alg3
#print axioms G5Tate3.onT_on
#print axioms G5Tate3.onT_off
#print axioms G5Tate3.onT_tau
#print axioms G5Tate3.onT_fix
#print axioms G5Tate3.g5
