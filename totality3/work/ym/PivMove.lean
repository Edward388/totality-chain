/-
  ym/PivMove — T45, CL1-b3 (Band0, region of BandP, step 47m-15f): pivots under triangular shifts, their existence, and small errors.
    mv, mv_s     the form x ↦ S D (x + u(x)), where each variable is moved by a linear form in the later ones, has **the same pivots**
    ex           μ |x|² + Σ w ℓ² with μ > 0 and w ≥ 0 is a form of ym/PivAdd: the pivots exist
    move         ym/PivAdd.many for a moved form: **S E (x + u(x)) ≤ S D x + Σ_k w_k ℓ_k(x)² gives ∏ p_i(E) ≤ ∏ (1 + w_k d_k) ∏ p_i(D)**, for any shift u
    near         **an error ε |x|² costs only the factor (1 + ε ν)^n**, if |x|² ≤ ν S D x
  So the shift and the linear forms of the modes need only be rational approximations of the exact ones with cosines; no irrational number is needed.  The forms of the
  box are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivAdd

namespace PivMove

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd

theorem zc_ev : ∀ (n : Nat) (x : Vc n), ev n (zc n) x = ratR.zero
  | 0, _ => rfl
  | n + 1, x => by
    show ratR.add (ratR.mul ratR.zero x.1) (ev n (zc n) x.2) = ratR.zero
    rw [zc_ev n x.2]
    lib_ring

/-! ## triangular shifts -/

/-- one linear form in the later variables for each variable -/
def Sh : Nat → Type
  | 0 => Unit
  | n + 1 => Vc n × Sh n

/-- x + u(x) -/
def ap : (n : Nat) → Sh n → Vc n → Vc n
  | 0, _, _ => ()
  | n + 1, u, x => (ratR.add x.1 (ev n u.1 x.2), ap n u.2 x.2)

/-- the linear form c(x + u(x)) -/
def pb : (n : Nat) → Sh n → Vc n → Vc n
  | 0, _, _ => ()
  | n + 1, u, c => (c.1, ln n c.1 u.1 (pb n u.2 c.2))

theorem ev_pb : ∀ (n : Nat) (u : Sh n) (c x : Vc n), ev n (pb n u c) x = ev n c (ap n u x)
  | 0, _, _, _ => rfl
  | n + 1, u, c, x => by
    show ratR.add (ratR.mul c.1 x.1) (ev n (ln n c.1 u.1 (pb n u.2 c.2)) x.2) = ratR.add (ratR.mul c.1 (ratR.add x.1 (ev n u.1 x.2))) (ev n c.2 (ap n u.2 x.2))
    rw [ev_ln, ev_pb n u.2 c.2 x.2]
    generalize ev n u.1 x.2 = a
    generalize ev n c.2 (ap n u.2 x.2) = b
    lib_ring

/-- the moved form -/
def mv : (n : Nat) → Sh n → PD n → PD n
  | 0, _, _ => ()
  | n + 1, u, D => ((D.1.1, ln n ratR.one u.1 (pb n u.2 D.1.2)), mv n u.2 D.2)

/-- **the moved form is the form at the moved point** -/
theorem mv_s : ∀ (n : Nat) (u : Sh n) (D : PD n) (x : Vc n), S n (mv n u D) x = S n D (ap n u x)
  | 0, _, _, _ => rfl
  | n + 1, u, D, x => by
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add x.1 (ev n (ln n ratR.one u.1 (pb n u.2 D.1.2)) x.2)) (ratR.add x.1 (ev n (ln n ratR.one u.1 (pb n u.2 D.1.2)) x.2)))) (S n (mv n u.2 D.2) x.2) =
      ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add x.1 (ev n u.1 x.2)) (ev n D.1.2 (ap n u.2 x.2))) (ratR.add (ratR.add x.1 (ev n u.1 x.2)) (ev n D.1.2 (ap n u.2 x.2))))) (S n D.2 (ap n u.2 x.2))
    rw [mv_s n u.2 D.2 x.2, ev_ln, ev_pb]
    generalize ev n u.1 x.2 = a
    generalize ev n D.1.2 (ap n u.2 x.2) = b
    generalize S n D.2 (ap n u.2 x.2) = c
    lib_ring

/-- **with the same pivots** -/
theorem mv_p : ∀ (n : Nat) (u : Sh n) (D : PD n), pd n (mv n u D) = pd n D
  | 0, _, _ => rfl
  | n + 1, u, D => congrArg (ratR.mul D.1.1) (mv_p n u.2 D.2)

theorem mv_ok : ∀ (n : Nat) (u : Sh n) (D : PD n), ok n D → ok n (mv n u D)
  | 0, _, _, _ => trivial
  | n + 1, u, D, h => ⟨h.1, mv_ok n u.2 D.2 h.2⟩

/-- **ym/PivAdd.many for a moved form** -/
theorem move (n : Nat) (D E : PD n) (hD : ok n D) (hE : ok n E) (u : Sh n) (l : List (Vc n × Q × Q))
    (hl : ∀ a, a ∈ l → ratO.le ratR.zero a.2.1 ∧ ratO.le ratR.zero a.2.2 ∧ ∀ x, ratO.le (ratR.mul (ev n a.1 x) (ev n a.1 x)) (ratR.mul a.2.2 (S n D x)))
    (h : ∀ x, ratO.le (S n E (ap n u x)) (ratR.add (S n D x) (sq n x l))) : ratO.le (pd n E) (ratR.mul (fc n l) (pd n D)) := by
  rw [← mv_p n u E]
  exact many n D (mv n u E) hD (mv_ok n u E hE) l hl (fun x => by rw [mv_s]; exact h x)

/-! ## existence -/

/-- |x|² -/
def nr : (n : Nat) → Vc n → Q
  | 0, _ => ratR.zero
  | n + 1, x => ratR.add (ratR.mul x.1 x.1) (nr n x.2)

theorem nr_nn : ∀ (n : Nat) (x : Vc n), ratO.le ratR.zero (nr n x)
  | 0, _ => ratO.le_refl _
  | n + 1, x => nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO x.1) (nr_nn n x.2)

def dg (μ : Q) : (n : Nat) → PD n
  | 0 => ()
  | n + 1 => ((μ, zc n), dg μ n)

theorem dg_s (μ : Q) : ∀ (n : Nat) (x : Vc n), S n (dg μ n) x = ratR.mul μ (nr n x)
  | 0, _ => by
    show ratR.zero = ratR.mul μ ratR.zero
    lib_ring
  | n + 1, x => by
    show ratR.add (ratR.mul μ (ratR.mul (ratR.add x.1 (ev n (zc n) x.2)) (ratR.add x.1 (ev n (zc n) x.2)))) (S n (dg μ n) x.2) = ratR.mul μ (ratR.add (ratR.mul x.1 x.1) (nr n x.2))
    rw [zc_ev, dg_s μ n x.2]
    generalize nr n x.2 = a
    lib_ring

theorem dg_ok (μ : Q) (h : Pos ratR ratO μ) : ∀ n, ok n (dg μ n)
  | 0 => trivial
  | n + 1 => ⟨h, dg_ok μ h n⟩

/-- squares with weights -/
def qf (n : Nat) (x : Vc n) : List (Vc n × Q) → Q
  | [] => ratR.zero
  | a :: l => ratR.add (ratR.mul a.2 (ratR.mul (ev n a.1 x) (ev n a.1 x))) (qf n x l)

/-- squares may be added to a form -/
theorem ex_ad (n : Nat) : ∀ (l : List (Vc n × Q)) (D : PD n), ok n D → (∀ a, a ∈ l → ratO.le ratR.zero a.2) → ∃ E : PD n, ok n E ∧ ∀ x, S n E x = ratR.add (S n D x) (qf n x l)
  | [], D, h, _ => ⟨D, h, fun x => by
      show S n D x = ratR.add (S n D x) ratR.zero
      generalize S n D x = u
      lib_ring⟩
  | a :: l, D, h, k => by
    obtain ⟨F, _, f1, _, f2, _, _⟩ := add n D h a.1 a.2 (k a (List.Mem.head _))
    obtain ⟨E, e1, e2⟩ := ex_ad n l F f1 (fun b hb => k b (List.Mem.tail _ hb))
    refine ⟨E, e1, fun x => ?_⟩
    rw [e2 x, f2 x]
    show _ = ratR.add (S n D x) (ratR.add (ratR.mul a.2 (ratR.mul (ev n a.1 x) (ev n a.1 x))) (qf n x l))
    generalize S n D x = u
    generalize ev n a.1 x = v
    generalize qf n x l = z
    lib_ring

/-- **the pivots exist** -/
theorem ex (n : Nat) (μ : Q) (hμ : Pos ratR ratO μ) (l : List (Vc n × Q)) (hl : ∀ a, a ∈ l → ratO.le ratR.zero a.2) :
    ∃ E : PD n, ok n E ∧ ∀ x, S n E x = ratR.add (ratR.mul μ (nr n x)) (qf n x l) := by
  obtain ⟨E, a, b⟩ := ex_ad n l (dg μ n) (dg_ok μ hμ n) hl
  exact ⟨E, a, fun x => by rw [b x, dg_s]⟩

/-! ## small errors -/

/-- a linear form which does not contain the first variable -/
def up1 (n : Nat) : List (Vc n × Q × Q) → List (Vc (n + 1) × Q × Q)
  | [] => []
  | a :: l => ((ratR.zero, a.1), a.2) :: up1 n l

/-- the coordinates -/
def co (ε ν : Q) : (n : Nat) → List (Vc n × Q × Q)
  | 0 => []
  | n + 1 => ((ratR.one, zc n), ε, ν) :: up1 n (co ε ν n)

theorem up1_sq (n : Nat) (x : Vc (n + 1)) : ∀ l, sq (n + 1) x (up1 n l) = sq n x.2 l
  | [] => rfl
  | a :: l => by
    show ratR.add (ratR.mul a.2.1 (ratR.mul (ratR.add (ratR.mul ratR.zero x.1) (ev n a.1 x.2)) (ratR.add (ratR.mul ratR.zero x.1) (ev n a.1 x.2)))) (sq (n + 1) x (up1 n l)) =
      ratR.add (ratR.mul a.2.1 (ratR.mul (ev n a.1 x.2) (ev n a.1 x.2))) (sq n x.2 l)
    rw [up1_sq n x l]
    generalize ev n a.1 x.2 = u
    generalize sq n x.2 l = v
    lib_ring

theorem co_sq (ε ν : Q) : ∀ (n : Nat) (x : Vc n), sq n x (co ε ν n) = ratR.mul ε (nr n x)
  | 0, _ => by
    show ratR.zero = ratR.mul ε ratR.zero
    lib_ring
  | n + 1, x => by
    show ratR.add (ratR.mul ε (ratR.mul (ratR.add (ratR.mul ratR.one x.1) (ev n (zc n) x.2)) (ratR.add (ratR.mul ratR.one x.1) (ev n (zc n) x.2)))) (sq (n + 1) x (up1 n (co ε ν n))) = ratR.mul ε (ratR.add (ratR.mul x.1 x.1) (nr n x.2))
    rw [zc_ev, up1_sq, co_sq ε ν n x.2]
    generalize nr n x.2 = a
    lib_ring

theorem up1_fc (n : Nat) : ∀ l, fc (n + 1) (up1 n l) = fc n l
  | [] => rfl
  | a :: l => congrArg (ratR.mul (ratR.add ratR.one (ratR.mul a.2.1 a.2.2))) (up1_fc n l)

theorem co_fc (ε ν : Q) : ∀ n, fc n (co ε ν n) = PivGau.pc (ratR.add ratR.one (ratR.mul ε ν)) n
  | 0 => rfl
  | n + 1 => by
    show ratR.mul (ratR.add ratR.one (ratR.mul ε ν)) (fc (n + 1) (up1 n (co ε ν n))) = ratR.mul (ratR.add ratR.one (ratR.mul ε ν)) (PivGau.pc (ratR.add ratR.one (ratR.mul ε ν)) n)
    rw [up1_fc, co_fc ε ν n]

theorem up1_mem (n : Nat) (P : Vc (n + 1) × Q × Q → Prop) : ∀ l, (∀ a, a ∈ l → P ((ratR.zero, a.1), a.2)) → ∀ b, b ∈ up1 n l → P b
  | [], _, _, h => nomatch h
  | a :: l, k, b, h => by
    cases h with
    | head => exact k a (List.Mem.head _)
    | tail _ h' => exact up1_mem n P l (fun c hc => k c (List.Mem.tail _ hc)) b h'

/-- each coordinate is at most |x| -/
theorem co_mem (ε ν : Q) : ∀ (n : Nat) (a : Vc n × Q × Q), a ∈ co ε ν n → a.2 = (ε, ν) ∧ ∀ x, ratO.le (ratR.mul (ev n a.1 x) (ev n a.1 x)) (nr n x)
  | 0, _, h => nomatch h
  | n + 1, a, h => by
    cases h with
    | head =>
      refine ⟨rfl, fun x => ?_⟩
      show ratO.le (ratR.mul (ratR.add (ratR.mul ratR.one x.1) (ev n (zc n) x.2)) (ratR.add (ratR.mul ratR.one x.1) (ev n (zc n) x.2))) (ratR.add (ratR.mul x.1 x.1) (nr n x.2))
      rw [zc_ev]
      refine of_cert ratR ratO _ _ _ (nr_nn n x.2) ?_
      generalize nr n x.2 = u
      lib_ring
    | tail _ h' =>
      refine up1_mem n (fun a => a.2 = (ε, ν) ∧ ∀ x, ratO.le (ratR.mul (ev (n + 1) a.1 x) (ev (n + 1) a.1 x)) (nr (n + 1) x)) (co ε ν n) (fun c hc => ?_) a h'
      obtain ⟨p, q⟩ := co_mem ε ν n c hc
      refine ⟨p, fun x => ?_⟩
      show ratO.le (ratR.mul (ratR.add (ratR.mul ratR.zero x.1) (ev n c.1 x.2)) (ratR.add (ratR.mul ratR.zero x.1) (ev n c.1 x.2))) (ratR.add (ratR.mul x.1 x.1) (nr n x.2))
      refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO x.1) (to_sub ratR ratO _ _ (q x.2))) ?_
      generalize ev n c.1 x.2 = u
      generalize nr n x.2 = v
      lib_ring

theorem sq_app (n : Nat) (x : Vc n) (l' : List (Vc n × Q × Q)) : ∀ l, sq n x (l ++ l') = ratR.add (sq n x l) (sq n x l')
  | [] => by
    show sq n x l' = ratR.add ratR.zero (sq n x l')
    generalize sq n x l' = u
    lib_ring
  | a :: l => by
    show ratR.add (ratR.mul a.2.1 (ratR.mul (ev n a.1 x) (ev n a.1 x))) (sq n x (l ++ l')) = ratR.add (ratR.add (ratR.mul a.2.1 (ratR.mul (ev n a.1 x) (ev n a.1 x))) (sq n x l)) (sq n x l')
    rw [sq_app n x l' l]
    generalize sq n x l = u
    generalize sq n x l' = v
    generalize ev n a.1 x = z
    lib_ring

theorem fc_app (n : Nat) (l' : List (Vc n × Q × Q)) : ∀ l, fc n (l ++ l') = ratR.mul (fc n l) (fc n l')
  | [] => (ratR.one_mul _).symm
  | a :: l => by
    show ratR.mul (ratR.add ratR.one (ratR.mul a.2.1 a.2.2)) (fc n (l ++ l')) = ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul a.2.1 a.2.2)) (fc n l)) (fc n l')
    rw [fc_app n l' l]
    generalize fc n l = u
    generalize fc n l' = v
    lib_ring

/-- **the bound with a small error** -/
theorem near (n : Nat) (D E : PD n) (hD : ok n D) (hE : ok n E) (u : Sh n) (l : List (Vc n × Q × Q))
    (hl : ∀ a, a ∈ l → ratO.le ratR.zero a.2.1 ∧ ratO.le ratR.zero a.2.2 ∧ ∀ x, ratO.le (ratR.mul (ev n a.1 x) (ev n a.1 x)) (ratR.mul a.2.2 (S n D x)))
    (ε ν : Q) (ε0 : ratO.le ratR.zero ε) (ν0 : ratO.le ratR.zero ν) (hν : ∀ x, ratO.le (nr n x) (ratR.mul ν (S n D x)))
    (h : ∀ x, ratO.le (S n E (ap n u x)) (ratR.add (ratR.add (S n D x) (sq n x l)) (ratR.mul ε (nr n x)))) :
    ratO.le (pd n E) (ratR.mul (ratR.mul (fc n l) (PivGau.pc (ratR.add ratR.one (ratR.mul ε ν)) n)) (pd n D)) := by
  rw [← co_fc, ← fc_app]
  refine move n D E hD hE u (l ++ co ε ν n) (fun a ha => ?_) (fun x => ?_)
  · cases TorusComb.mem_ap a _ _ ha with
    | inl k => exact hl a k
    | inr k =>
      obtain ⟨p, q⟩ := co_mem ε ν n a k
      rw [p]
      exact ⟨ε0, ν0, fun x => ratO.le_trans _ _ _ (q x) (hν x)⟩
  · rw [sq_app, co_sq]
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (h x)) ?_
    generalize S n D x = a
    generalize sq n x l = b
    generalize nr n x = c
    generalize S n E (ap n u x) = d
    lib_ring

end PivMove
#print axioms PivMove.zc_ev
#print axioms PivMove.ev_pb
#print axioms PivMove.mv_s
#print axioms PivMove.mv_p
#print axioms PivMove.mv_ok
#print axioms PivMove.move
#print axioms PivMove.nr_nn
#print axioms PivMove.dg_s
#print axioms PivMove.dg_ok
#print axioms PivMove.ex_ad
#print axioms PivMove.ex
#print axioms PivMove.up1_sq
#print axioms PivMove.co_sq
#print axioms PivMove.up1_fc
#print axioms PivMove.co_fc
#print axioms PivMove.up1_mem
#print axioms PivMove.co_mem
#print axioms PivMove.sq_app
#print axioms PivMove.fc_app
#print axioms PivMove.near
