/-
  lib/acc/AccNofCube.lean — T46 shared library, P vs NP cell 5' (round 35, wall W6): the cube identity of sum
  protocols. On the 2^m points of a combinatorial cube (coordinate s m chooses between two inputs on block m), the
  sum over even and the sum over odd corners agree for every function that ignores one of the first m coordinates
  (evS m G s = odS m G s, cube_one), sums of such functions included (cube_add, cube_sum). In a k+1-player sum
  protocol (AccNofFanin.SumProt) player j's number ignores block j, so the referee's input g = Σ_j c_j has equal even
  and odd cube sums on every cube (cube_prot): the exact algebraic constraint a NofGoal lower bound must exploit.
    upd, evS, odS          the update of one coordinate and the even/odd corner sums
    ev_congr               the corner sums only see the coordinates that G sees
    cube_one, cube_sum     the identity for one function and for a sum over players
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNofFanin

namespace LibAccNofCube

def upd (s : Nat → Bool) (m : Nat) (b : Bool) (i : Nat) : Bool := cond (Nat.beq i m) b (s i)

/-- even and odd corner sums over the first m coordinates (as a pair). -/
def eo (G : (Nat → Bool) → Nat) : Nat → (Nat → Bool) → Nat × Nat
  | 0, s => (G s, 0)
  | m + 1, s => ((eo G m (upd s m false)).1 + (eo G m (upd s m true)).2,
      (eo G m (upd s m false)).2 + (eo G m (upd s m true)).1)

def evS (G : (Nat → Bool) → Nat) (m : Nat) (s : Nat → Bool) : Nat := (eo G m s).1

def odS (G : (Nat → Bool) → Nat) (m : Nat) (s : Nat → Bool) : Nat := (eo G m s).2

/-- G ignores coordinate j. -/
def Ign (j : Nat) (G : (Nat → Bool) → Nat) : Prop := ∀ s s' : Nat → Bool, (∀ i, i ≠ j → s i = s' i) → G s = G s'

theorem beq_self : ∀ m : Nat, Nat.beq m m = true
  | 0 => rfl
  | m + 1 => beq_self m

theorem ne_of_beq_false {i m : Nat} (h : Nat.beq i m = false) : i ≠ m := fun e => by
  rw [e, beq_self] at h; exact Bool.noConfusion h

theorem upd_agree {j : Nat} {s s' : Nat → Bool} (h : ∀ i, i ≠ j → s i = s' i) (m : Nat) (b : Bool) :
    ∀ i, i ≠ j → upd s m b i = upd s' m b i := fun i hi => by
  unfold upd; cases Nat.beq i m with
  | true => rfl
  | false => exact h i hi

/-- the corner sums only see what G sees. -/
theorem ev_congr (j : Nat) (G : (Nat → Bool) → Nat) (hG : Ign j G) : ∀ m (s s' : Nat → Bool),
    (∀ i, i ≠ j → s i = s' i) → evS G m s = evS G m s' ∧ odS G m s = odS G m s'
  | 0, s, s', h => ⟨hG s s' h, rfl⟩
  | m + 1, s, s', h =>
    have h0 := ev_congr j G hG m _ _ (upd_agree h m false)
    have h1 := ev_congr j G hG m _ _ (upd_agree h m true)
    ⟨show evS G m (upd s m false) + odS G m (upd s m true) = evS G m (upd s' m false) + odS G m (upd s' m true) by
        rw [h0.1, h1.2],
     show odS G m (upd s m false) + evS G m (upd s m true) = odS G m (upd s' m false) + evS G m (upd s' m true) by
        rw [h0.2, h1.1]⟩

theorem upd_flip (s : Nat → Bool) (m : Nat) : ∀ i, i ≠ m → upd s m false i = upd s m true i := fun i hi => by
  unfold upd
  cases e : Nat.beq i m with
  | true => exact absurd (Nat.eq_of_beq_eq_true e) hi
  | false => rfl

/-- **Cube identity for one function**: if G ignores a coordinate j < m, even and odd corner sums agree. -/
theorem cube_one (j : Nat) (G : (Nat → Bool) → Nat) (hG : Ign j G) : ∀ m, j < m → ∀ s, evS G m s = odS G m s
  | 0, h, _ => absurd h (Nat.not_lt_zero j)
  | m + 1, h, s => by
    show evS G m (upd s m false) + odS G m (upd s m true) = odS G m (upd s m false) + evS G m (upd s m true)
    match Nat.lt_or_ge j m with
    | Or.inl hj => rw [cube_one j G hG m hj (upd s m false), cube_one j G hG m hj (upd s m true)]
    | Or.inr hj =>
      have hjm : j = m := Nat.le_antisymm (Nat.le_of_lt_succ h) hj
      have hG' : Ign m G := hjm ▸ hG
      have e := ev_congr m G hG' m (upd s m false) (upd s m true) (upd_flip s m)
      rw [e.1, e.2]; exact Nat.add_comm _ _

theorem cube_add (G H : (Nat → Bool) → Nat) : ∀ m s,
    evS (fun t => G t + H t) m s = evS G m s + evS H m s ∧ odS (fun t => G t + H t) m s = odS G m s + odS H m s
  | 0, _ => ⟨rfl, rfl⟩
  | m + 1, s =>
    have a := cube_add G H m (upd s m false)
    have b := cube_add G H m (upd s m true)
    ⟨show evS (fun t => G t + H t) m (upd s m false) + odS (fun t => G t + H t) m (upd s m true) =
        evS G m (upd s m false) + odS G m (upd s m true) + (evS H m (upd s m false) + odS H m (upd s m true)) by
        rw [a.1, b.2]
        generalize evS G m (upd s m false) = p; generalize odS G m (upd s m true) = q
        generalize evS H m (upd s m false) = u; generalize odS H m (upd s m true) = v
        lib_nat,
     show odS (fun t => G t + H t) m (upd s m false) + evS (fun t => G t + H t) m (upd s m true) =
        odS G m (upd s m false) + evS G m (upd s m true) + (odS H m (upd s m false) + evS H m (upd s m true)) by
        rw [a.2, b.1]
        generalize odS G m (upd s m false) = p; generalize evS G m (upd s m true) = q
        generalize odS H m (upd s m false) = u; generalize evS H m (upd s m true) = v
        lib_nat⟩

/-- Σ_{j < n} c j t. -/
def sumJ (c : Nat → (Nat → Bool) → Nat) : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, t => sumJ c n t + c n t

theorem cube_zero0 : ∀ m s, evS (fun _ => 0) m s = odS (fun _ => 0) m s
  | 0, _ => rfl
  | m + 1, s => by
    show evS (fun _ => 0) m (upd s m false) + odS (fun _ => 0) m (upd s m true) =
      odS (fun _ => 0) m (upd s m false) + evS (fun _ => 0) m (upd s m true)
    rw [cube_zero0 m (upd s m false), cube_zero0 m (upd s m true)]

/-- **Cube identity for a sum over players**: player j ignores coordinate j, j < n ≤ m. -/
theorem cube_sum (c : Nat → (Nat → Bool) → Nat) (hc : ∀ j, Ign j (c j)) (m : Nat) :
    ∀ n, n ≤ m → ∀ s, evS (sumJ c n) m s = odS (sumJ c n) m s
  | 0, _, s => cube_zero0 m s
  | n + 1, h, s => by
    have e := cube_add (sumJ c n) (c n) m s
    show evS (fun t => sumJ c n t + c n t) m s = odS (fun t => sumJ c n t + c n t) m s
    rw [e.1, e.2, cube_sum c hc m n (Nat.le_of_succ_le h) s, cube_one n (c n) (hc n) m h s]

/-- the cube point: coordinate s (part i) chooses x1 i or x0 i. -/
def sel (part : Nat → Nat) (x0 x1 : Nat → Bool) (s : Nat → Bool) (i : Nat) : Bool := cond (s (part i)) (x1 i) (x0 i)

/-- **Sum protocols satisfy the cube identity**: if player j's number never depends on block j, the referee's
    input g = Σ_{j ≤ k} c_j has equal even and odd sums on the cube spanned by any two inputs x0, x1. -/
theorem cube_prot (part : Nat → Nat) (k : Nat) (c : Nat → (Nat → Bool) → Nat)
    (hc : ∀ j x x', (∀ i, part i ≠ j → x i = x' i) → c j x = c j x') (x0 x1 : Nat → Bool) (s : Nat → Bool) :
    evS (sumJ (fun j t => c j (sel part x0 x1 t)) (k + 1)) (k + 1) s =
      odS (sumJ (fun j t => c j (sel part x0 x1 t)) (k + 1)) (k + 1) s :=
  cube_sum _ (fun j t t' ht => hc j _ _ (fun i hi => by
    unfold sel; rw [ht (part i) hi])) (k + 1) (k + 1) (Nat.le_refl _) s

end LibAccNofCube

#print axioms LibAccNofCube.beq_self
#print axioms LibAccNofCube.ne_of_beq_false
#print axioms LibAccNofCube.upd_agree
#print axioms LibAccNofCube.ev_congr
#print axioms LibAccNofCube.upd_flip
#print axioms LibAccNofCube.cube_one
#print axioms LibAccNofCube.cube_add
#print axioms LibAccNofCube.cube_zero0
#print axioms LibAccNofCube.cube_sum
#print axioms LibAccNofCube.cube_prot
