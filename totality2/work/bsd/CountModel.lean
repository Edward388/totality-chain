/-
  bsd/CountModel.lean — T39 cycle 7: the point count of a general Weierstrass model at every odd prime
  (hasse_H1 with a₁, a₃: y² + (a₁x + a₃)y = f(x)).

  Lean 4 core plus bsd/CountGeneral (ESChain, QRChain, FrobChain, FTAChain). Hand proofs.

    rot_one, rot          Σ_{y<p} g(⟨y + s⟩) = Σ_{y<p} g(y): a shift of residues is a bijection
    legV_congr            (d | p) depends only on d mod p
    two_inv               2s + 1 ≡ B (mod p) for s = (h+1)(B + 2h), p = 2h + 1
    cntB_eq               #{y : y² + B y ≡ c} = 1 + (4c + B² | p), every odd prime, every B, c
    count_model           #E(F_p) = 1 + Σ_x (1 + (4(P(x) + (p−1)Q(x)) + B(x)² | p)) for
                          y² + B(x) y + Q(x) = P(x) (B(x) = a₁x + a₃; Q, P carry the cubic)
-/
import bsd.CountGeneral

namespace CountModel
open FTAChain FrobChain QRChain ESChain CountGeneral

/-! ## Rotating residues -/

theorem sum_front (f : Nat → Nat) : ∀ n, sumTo (n + 1) f = f 0 + sumTo n (fun y => f (y + 1))
  | 0 => by show 0 + f 0 = f 0 + 0; rw [nadd_comm]
  | n + 1 => by
    show sumTo (n + 1) f + f (n + 1) = f 0 + (sumTo n (fun y => f (y + 1)) + f (n + 1))
    rw [sum_front f n, nadd_assoc]

/-- Shift by one: Σ_{y<p} g(⟨y+1⟩) = Σ_{y<p} g(y). -/
theorem rot_one (m' : Nat) (g : Nat → Nat) :
    sumTo (m' + 1) (fun y => g (rem (m' + 1) (y + 1))) = sumTo (m' + 1) g := by
  rw [sum_front g m']
  show sumTo m' (fun y => g (rem (m' + 1) (y + 1))) + g (rem (m' + 1) (m' + 1)) = _
  have e0 : rem (m' + 1) (m' + 1) = 0 := by
    have := rem_add_mul m' 0 1
    rw [Nat.one_mul, Nat.add_zero] at this
    rw [this]; rfl
  rw [e0, nadd_comm]
  congr 1
  exact sum_ext _ _ _ (fun y hy => by rw [rem_of_lt m' (y + 1) (Nat.succ_lt_succ hy)])

theorem rem_rem_add (m' a b : Nat) : rem (m' + 1) (rem (m' + 1) a + b) = rem (m' + 1) (a + b) :=
  rem_add_congr m' _ _ b (rem_idem m' a)

theorem sum_rem (m' : Nat) (g : Nat → Nat) :
    sumTo (m' + 1) (fun y => g (rem (m' + 1) y)) = sumTo (m' + 1) g :=
  sum_ext _ _ _ (fun y hy => by rw [rem_of_lt m' y hy])

/-- Shift by s. -/
theorem rot (m' : Nat) : ∀ (s : Nat) (g : Nat → Nat),
    sumTo (m' + 1) (fun y => g (rem (m' + 1) (y + s))) = sumTo (m' + 1) g
  | 0, g => sum_rem m' g
  | s + 1, g => by
    have e : ∀ y, g (rem (m' + 1) (y + (s + 1))) = (fun z => g (rem (m' + 1) (z + 1))) (rem (m' + 1) (y + s)) := by
      intro y; show _ = g (rem (m' + 1) (rem (m' + 1) (y + s) + 1)); rw [rem_rem_add]; rfl
    rw [sum_ext _ _ _ (fun y _ => e y), rot m' s (fun z => g (rem (m' + 1) (z + 1))), rot_one]

/-! ## The Legendre symbol sees residues only -/

theorem sqS_congr (m a b : Nat) (h : rem m a = rem m b) : ∀ n, sqS m a n = sqS m b n
  | 0 => by show Nat.beq (rem m (0 * 0)) (rem m a) = Nat.beq (rem m (0 * 0)) (rem m b); rw [h]
  | n + 1 => by
    show (sqS m a n || Nat.beq (rem m ((n + 1) * (n + 1))) (rem m a))
      = (sqS m b n || Nat.beq (rem m ((n + 1) * (n + 1))) (rem m b))
    rw [sqS_congr m a b h n, h]

theorem legV_congr (p a b : Nat) (h : rem p a = rem p b) : legV p a = legV p b := by
  unfold legV legB
  rw [h, sqS_congr p a b h p]

/-! ## Completing the square with a shift -/

theorem succ_add_succ (h : Nat) : (h + 1) + (h + 1) = h + h + 1 + 1 := by
  rw [Nat.succ_add]; rfl

/-- 2s + 1 = (B + 2h + 1)(2h + 1) + B for s = (h+1)(B + 2h). -/
theorem two_inv_eq (h B : Nat) :
    (h + 1) * (B + (h + h)) + (h + 1) * (B + (h + h)) + 1 = (B + (h + h) + 1) * (h + h + 1) + B := by
  have l : (h + 1) * (B + (h + h)) + (h + 1) * (B + (h + h))
      = (h + h + 1) * (B + (h + h)) + (B + (h + h)) := by
    rw [← nright_distrib, succ_add_succ, Nat.succ_mul]
  have r : (B + (h + h) + 1) * (h + h + 1) = (h + h + 1) * (B + (h + h)) + (h + h + 1) := by
    rw [nmul_comm, Nat.mul_succ]
  have m : B + (h + h) + 1 = h + h + 1 + B := by
    rw [nadd_assoc, nadd_comm]
  rw [l, r, nadd_assoc, m, ← nadd_assoc]

theorem two_inv (h B : Nat) :
    rem (h + h + 1) ((h + 1) * (B + (h + h)) + (h + 1) * (B + (h + h)) + 1) = rem (h + h + 1) B := by
  rw [two_inv_eq]
  exact rem_add_mul (h + h) B (B + (h + h) + 1)

/-- (y+s)² + (y+s) = y² + (2s+1) y + (s² + s). -/
theorem shift_square (y s : Nat) :
    (y + s) * (y + s) + (y + s) = y * y + (s + s + 1) * y + (s * s + s) := by
  rw [sq_expand, nleft_distrib s y (y + s), nleft_distrib s y s, nright_distrib (s + s) 1 y,
    nright_distrib s s y, Nat.one_mul, nmul_comm s y]
  generalize y * y = Y
  generalize y * s = A
  generalize s * s = S2
  -- Y + (A + (A + S2)) + (y + s) = Y + (A + A + y) + (S2 + s)
  have l : Y + (A + (A + S2)) + (y + s) = Y + (A + (A + (y + (S2 + s)))) := by
    rw [nadd_assoc Y, nadd_assoc A, nadd_assoc A, ← nadd_assoc S2 y s, nadd_comm S2 y, nadd_assoc y]
  have r : Y + (A + A + y) + (S2 + s) = Y + (A + (A + (y + (S2 + s)))) := by
    rw [nadd_assoc Y, nadd_assoc (A + A), nadd_assoc A]
  rw [l, r]

def cntB (p B c : Nat) : Nat := sumTo p (fun y => b2n (Nat.beq (rem p (y * y + B * y)) (rem p c)))

/-- **#{y : y² + By ≡ c} = 1 + (4c + B² | p)**, every odd prime p, every B, c. -/
theorem cntB_eq (h : Nat) (hp : Pr (h + h + 1)) (B c : Nat) :
    cntB (h + h + 1) B c = legV (h + h + 1) (4 * c + B * B) := by
  let s := (h + 1) * (B + (h + h))
  let c' := c + (s * s + s)
  have hs : rem (h + h + 1) (s + s + 1) = rem (h + h + 1) B := two_inv h B
  -- per y: the shifted equation
  have per : ∀ y, b2n (Nat.beq (rem (h + h + 1) (y * y + B * y)) (rem (h + h + 1) c))
      = b2n (Nat.beq (rem (h + h + 1) (rem (h + h + 1) (y + s) * rem (h + h + 1) (y + s) + rem (h + h + 1) (y + s)))
          (rem (h + h + 1) c')) := by
    intro y
    have e1 : rem (h + h + 1) (rem (h + h + 1) (y + s) * rem (h + h + 1) (y + s) + rem (h + h + 1) (y + s))
        = rem (h + h + 1) (y * y + B * y + (s * s + s)) := by
      rw [rem_add_congr2 (h + h) _ ((y + s) * (y + s)) _ (y + s)
          (rem_mul_congr2 (h + h) _ _ _ _ (rem_idem (h + h) _) (rem_idem (h + h) _)) (rem_idem (h + h) _),
        shift_square]
      exact rem_add_congr (h + h) _ _ _ (rem_add_congr' (h + h) _ _ (y * y) (rem_mul_congr (h + h) _ _ y hs))
    rw [e1, b2n_beq, b2n_beq]
    apply ite_iff
    exact ⟨fun e => rem_add_congr (h + h) _ _ _ e, fun e => rem_cancel_add (h + h) _ _ _ e⟩
  unfold cntB
  rw [sum_ext _ _ _ (fun y _ => per y),
    rot (h + h) s (fun z => b2n (Nat.beq (rem (h + h + 1) (z * z + z)) (rem (h + h + 1) c')))]
  show cntY (h + h + 1) c' = _
  rw [cnt_sq h c' hp]
  apply legV_congr
  -- 4c' + 1 = 4c + (2s+1)² ≡ 4c + B²
  have e2 : 4 * c' + 1 = 4 * c + (s + s + 1) * (s + s + 1) := by
    rw [odd_sq]
    show 4 * (c + (s * s + s)) + 1 = 4 * c + (4 * (s * s + s) + 1)
    rw [nleft_distrib, nadd_assoc]
  rw [e2]
  exact rem_add_congr' (h + h) _ _ (4 * c) (rem_mul_congr2 (h + h) _ _ _ _ hs hs)

/-! ## The general model -/

/-- Affine solutions of y² + B(x) y + Q(x) ≡ P(x). -/
def affM (B Q P : Nat → Nat) (p : Nat) : Nat :=
  sumTo p (fun x => sumTo p (fun y => b2n (Nat.beq (rem p (y * y + B x * y + Q x)) (rem p (P x)))))

/-- **Point count of a general model, every odd prime.** With B(x) = a₁x + a₃ and the cubic split
    as P − Q (both with nonnegative coefficients):
    #E(F_p) = 1 + Σ_x (1 + (4(P(x) + (p−1)Q(x)) + B(x)² | p)). -/
theorem count_model (h : Nat) (hp : Pr (h + h + 1)) (B Q P : Nat → Nat) :
    affM B Q P (h + h + 1) + 1
      = 1 + sumTo (h + h + 1) (fun x => legV (h + h + 1) (4 * (P x + (h + h) * Q x) + B x * B x)) := by
  have e : ∀ x, sumTo (h + h + 1) (fun y => b2n (Nat.beq (rem (h + h + 1) (y * y + B x * y + Q x)) (rem (h + h + 1) (P x))))
      = cntB (h + h + 1) (B x) (P x + (h + h) * Q x) := by
    intro x
    unfold cntB
    apply sum_ext
    intro y _
    rw [b2n_beq, b2n_beq]
    apply ite_iff
    rw [← shift_mul (h + h) (P x) (Q x)]
    exact ⟨rem_cancel_add (h + h) _ _ (Q x), rem_add_congr (h + h) _ _ (Q x)⟩
  unfold affM
  rw [sum_ext _ _ _ (fun x _ => e x), sum_ext _ _ _ (fun x _ => cntB_eq h hp (B x) _)]
  exact nadd_comm _ _

/-- 14a: y² + xy + y = x³ + 4x − 6, i.e. B = x + 1, Q = 6, P = x³ + 4x. -/
theorem count_14a (h : Nat) (hp : Pr (h + h + 1)) :
    affM (fun x => x + 1) (fun _ => 6) (fun x => x * x * x + 4 * x) (h + h + 1) + 1
      = 1 + sumTo (h + h + 1) (fun x => legV (h + h + 1)
          (4 * (x * x * x + 4 * x + (h + h) * 6) + (x + 1) * (x + 1))) :=
  count_model h hp _ _ _

end CountModel

#print axioms CountModel.sum_front
#print axioms CountModel.rot_one
#print axioms CountModel.rem_rem_add
#print axioms CountModel.sum_rem
#print axioms CountModel.rot
#print axioms CountModel.sqS_congr
#print axioms CountModel.legV_congr
#print axioms CountModel.succ_add_succ
#print axioms CountModel.two_inv_eq
#print axioms CountModel.two_inv
#print axioms CountModel.shift_square
#print axioms CountModel.cntB_eq
#print axioms CountModel.count_model
#print axioms CountModel.count_14a
