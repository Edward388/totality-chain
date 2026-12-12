/-
  ym/SecondRingStep — T45, G48b (one heat step at list level). With X the list of the first N bond-moving
  coefficients c_n = C_n(L+2) of the heat list, Y the list of the first K+2 coefficients of X·X (cgc), and
  Z = decM 0 Y the decimated list, the fundamental ratio does not increase:
    u(Z) = Z₁/(2Z₀) ≤ Q⁶ = u(H),   i.e.  Z₁ ≤ 2Q⁶ Z₀,
  under 0 ≤ Q ≤ 1, 4Q³ ≤ 1, 108Q¹⁰ + 384Q⁴ ≤ 64 (Q ≤ 0.63). Lean 4 core only, no axioms.
-/
import ym.SecondRingChain
import ym.DecU

namespace SecondRingStep

open YMChain LinkIntegral SU2Char QBinom SecondRingC1 HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def cl (f : Nat → R) : Nat → Nat → List R
  | _, 0 => []
  | m, N + 1 => f m :: cl f (m + 1) N

theorem len_cl (f : Nat → R) : ∀ N m, (cl f m N).length = N
  | 0, _ => rfl
  | N + 1, m => by show (cl f (m + 1) N).length + 1 = N + 1; rw [len_cl f N (m + 1)]

theorem co_cl (f : Nat → R) (hf : ∀ n, O.le K.zero (f n)) : ∀ N m j,
    O.le K.zero (co K (cl f m N) j) ∧ O.le (co K (cl f m N) j) (f (m + j))
  | 0, m, j => ⟨O.le_refl _, hf (m + j)⟩
  | N + 1, m, 0 => ⟨hf m, O.le_refl _⟩
  | N + 1, m, j + 1 => by
    have := co_cl f hf N (m + 1) j
    rw [show m + (j + 1) = m + 1 + j by lib_nat]; exact this

theorem co_cl_lt (f : Nat → R) : ∀ N m j, j < N → co K (cl f m N) j = f (m + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, m, 0, _ => rfl
  | N + 1, m, j + 1, h => by
    show co K (cl f (m + 1) N) j = _
    rw [co_cl_lt f N (m + 1) j (Nat.lt_of_succ_lt_succ h), show m + 1 + j = m + (j + 1) by lib_nat]

/-- the Clebsch–Gordan product of a list with itself is the double sum C over its entries -/
theorem cgc_eq (X : List R) (n : Nat) : MigdalCone.cgc K X X n = C K (co K X) X.length n := by
  unfold MigdalCone.cgc C
  rw [TripleA.dot_sumN]
  apply SecondRing.sumN_ext_lt K _ _ X.length
  intro j _
  rw [TripleA.dot_sumN, ← sumN_mul]
  apply SecondRing.sumN_ext_lt K _ _ X.length
  intro k _
  rw [Nat.zero_add, Nat.zero_add]; lib_ring

theorem sq_nn (a : R) : O.le K.zero (K.mul a a) := by
  cases O.le_total K.zero a with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have hn : O.le K.zero (K.neg a) := by
      have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
      rw [show K.add a (K.neg a) = K.zero by lib_ring, show K.add K.zero (K.neg a) = K.neg a by lib_ring] at this; exact this
    have := O.mul_nonneg _ _ hn hn
    rw [show K.mul (K.neg a) (K.neg a) = K.mul a a by lib_ring] at this; exact this

/-- **G48b: one heat step does not increase u** -/
theorem heat_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h4 : O.le (K.mul (cN K 4) (pwR K Q 3)) K.one)
    (hq : O.le (K.add (K.mul (cN K 108) (pwR K Q 10)) (K.mul (cN K 384) (pwR K Q 4))) (cN K 64)) (L N K' : Nat) :
    O.le (co K (MigdalCone.decM K O F 0 (cl (fun n => MigdalCone.cgc K (cl (C K (hH K Q) (L + 2)) 0 N)
              (cl (C K (hH K Q) (L + 2)) 0 N) n) 0 (K' + 2))) 1)
      (K.mul (K.mul (cN K 2) (pwR K Q 6)) (co K (MigdalCone.decM K O F 0 (cl (fun n => MigdalCone.cgc K
              (cl (C K (hH K Q) (L + 2)) 0 N) (cl (C K (hH K Q) (L + 2)) 0 N) n) 0 (K' + 2))) 0)) := by
  generalize hc : C K (hH K Q) (L + 2) = c
  have hHn := hH_nn K O h1 Q hQ0
  have cn : ∀ n, O.le K.zero (c n) := fun n => hc ▸ SecondRingA1.C_nn K O h1 (hH K Q) hHn (L + 2) n
  generalize hX : cl c 0 N = X
  have hlen : X.length = N := hX ▸ len_cl c N 0
  have cX := fun j => hX ▸ co_cl K O c cn N 0 j
  have cXn : ∀ j, O.le K.zero (co K X j) := fun j => (cX j).1
  -- y₀ = B_N, y₁ ≤ 2 A_N
  have y0 : MigdalCone.cgc K X X 0 = SecondRingAlg2.B K c N := by
    rw [cgc_eq, c0_eq, hlen]
    unfold SecondRingAlg2.B
    apply SecondRing.sumN_ext_lt K _ _ N
    intro j hj
    rw [← hX, co_cl_lt K c N 0 j hj, Nat.zero_add]
  have y1 : O.le (MigdalCone.cgc K X X 1) (K.add (SecondRingAlg2.A K c N) (SecondRingAlg2.A K c N)) := by
    rw [cgc_eq, hlen]
    refine O.le_trans _ _ _ (c1_le K O h1 (co K X) cXn N) ?_
    have m : O.le (sumN K (fun j => K.mul (co K X j) (co K X (j + 1))) N) (SecondRingAlg2.A K c N) := by
      unfold SecondRingAlg2.A
      apply sumN_mono K O; intro j
      have a := O.mul_le_mul_right _ _ (co K X (j + 1)) (by have := (cX j).2; rw [Nat.zero_add] at this; exact this) (cXn _)
      have b := O.mul_le_mul_right _ _ (c j) (by have := (cX (j + 1)).2; rw [Nat.zero_add] at this; exact this) (cn j)
      rw [K.mul_comm (co K X (j + 1)) (c j), K.mul_comm (c (j + 1)) (c j)] at b
      exact O.le_trans _ _ _ a b
    exact O.add_le_add _ _ _ _ m m
  have y1n : O.le K.zero (MigdalCone.cgc K X X 1) := by rw [cgc_eq]; exact SecondRingA1.C_nn K O h1 _ cXn _ 1
  have ch := SecondRingChain.heat_chain K O h1 h10 Q hQ0 hQ1 h4 hq L N
  rw [hc] at ch
  generalize SecondRingAlg2.A K c N = a at y1 ch
  generalize SecondRingAlg2.B K c N = b at y0 ch
  generalize hz : MigdalCone.cgc K X X 1 = z at y1 y1n
  -- z⁴ ≤ 16 a⁴ ≤ 16 Q⁶ b⁴
  have z2 := SecondRingAlg.sq_mono K O _ _ y1n y1
  have z4 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ y1n y1n) z2
  rw [show K.mul (K.mul (K.add a a) (K.add a a)) (K.mul (K.add a a) (K.add a a))
      = K.mul (cN K 16) (K.mul (K.mul a a) (K.mul a a)) by unfold cN; lib_ring] at z4
  have z16 := O.le_trans _ _ _ z4 (by
    have := O.mul_le_mul_right _ _ (cN K 16) ch (SU2CharExp.cN_nn K O h1 16)
    rw [K.mul_comm, K.mul_comm (K.mul (pwR K Q 6) _)] at this; exact this)
  -- decimated entries
  have e1 : co K (MigdalCone.decM K O F 0 (cl (fun n => MigdalCone.cgc K X X n) 0 (K' + 2))) 1
      = K.mul (pwR K (MigdalCone.cgc K X X 1) 4) (pwR K (F.inv (cN K 2)) 3) := rfl
  have e0 : co K (MigdalCone.decM K O F 0 (cl (fun n => MigdalCone.cgc K X X n) 0 (K' + 2))) 0
      = K.mul (pwR K (MigdalCone.cgc K X X 0) 4) (pwR K (F.inv (cN K 1)) 3) := rfl
  rw [e1, e0, y0]
  generalize hi1 : F.inv (cN K 1) = i1
  generalize hi2 : F.inv (cN K 2) = i2
  have c1ne : cN K 1 ≠ K.zero := GridQ.cN_pos K O h1 h10 0
  have c2ne : cN K 2 ≠ K.zero := GridQ.cN_pos K O h1 h10 1
  have m1 := F.mul_inv _ c1ne
  have m2 := F.mul_inv _ c2ne
  rw [hi1] at m1; rw [hi2] at m2
  have i1e : i1 = K.one := by
    rw [show cN K 1 = K.one by unfold cN; lib_ring, K.one_mul] at m1; exact m1
  have i2n : O.le K.zero i2 := hi2 ▸ F.inv_pos _ (SU2CharExp.cN_nn K O h1 2) c2ne
  have p3n : O.le K.zero (pwR K i2 3) := AreaLower.pw_nn K O i2 i2n h1 3
  have p8 : K.mul (cN K 8) (pwR K i2 3) = K.one := by
    show K.mul (cN K 8) (K.mul (K.mul (K.mul K.one i2) i2) i2) = K.one
    rw [show K.mul (cN K 8) (K.mul (K.mul (K.mul K.one i2) i2) i2)
      = K.mul (K.mul (K.mul (cN K 2) i2) (K.mul (cN K 2) i2)) (K.mul (cN K 2) i2) by unfold cN; lib_ring, m2]
    lib_ring
  rw [i1e, hz]
  have pz : pwR K z 4 = K.mul (K.mul z z) (K.mul z z) := by
    show K.mul (K.mul (K.mul (K.mul K.one z) z) z) z = _; lib_ring
  have pb : pwR K b 4 = K.mul (K.mul b b) (K.mul b b) := by
    show K.mul (K.mul (K.mul (K.mul K.one b) b) b) b = _; lib_ring
  rw [pz, pb]
  have t := O.mul_le_mul_right _ _ (pwR K i2 3) z16 p3n
  refine O.le_trans _ _ _ t ?_
  rw [show K.mul (K.mul (cN K 16) (K.mul (pwR K Q 6) (K.mul (K.mul b b) (K.mul b b)))) (pwR K i2 3)
      = K.mul (K.mul (K.mul (cN K 2) (pwR K Q 6)) (K.mul (K.mul b b) (K.mul b b))) (K.mul (cN K 8) (pwR K i2 3)) by
        unfold cN; lib_ring, p8,
    show pwR K K.one 3 = K.one by show K.mul (K.mul (K.mul K.one K.one) K.one) K.one = K.one; lib_ring]
  rw [show K.mul (K.mul (K.mul (cN K 2) (pwR K Q 6)) (K.mul (K.mul b b) (K.mul b b))) K.one
      = K.mul (K.mul (cN K 2) (pwR K Q 6)) (K.mul (K.mul (K.mul b b) (K.mul b b)) K.one) by lib_ring]
  exact O.le_refl _

end SecondRingStep

#print axioms SecondRingStep.len_cl
#print axioms SecondRingStep.co_cl
#print axioms SecondRingStep.co_cl_lt
#print axioms SecondRingStep.cgc_eq
#print axioms SecondRingStep.sq_nn
#print axioms SecondRingStep.heat_step
