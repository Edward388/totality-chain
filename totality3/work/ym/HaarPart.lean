/-
  ym/HaarPart — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l1): integration by parts for finite sums which are invariant under a rational
  one-parameter family of moves.
    Ex m f D   the function f along the moves φ_t is a polynomial in t over (1 + t²)^m: (1 + t²)^m f(φ_t u) = f(u) + t D(u) + t² (…), with a bounded degree
    ex_c, ex_one, ex_mul, ex_add, ex_cg   constants, products and sums: **D is a derivation**, D(f f') = f D(f') + D(f) f'
    part       **if the weighted sum of f ∘ φ_t is the sum of f for every rational t, then the sum of D is 0**
    byp        so Σ w D(f) f' = − Σ w f D(f')
  The proof compares t with −t and uses that a polynomial with more roots than its degree is 0; no limit is taken.  For SU(2) the moves are the products with the unit
  quaternions ((1 − t²)/(1 + t²), 2 t/(1 + t²) e); this is not done here.  Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import lib.Poly
import lib.RatField
import ym.CubeMono
import ym.HomPos
import ym.LimLe
import ym.LinkIntegral

namespace HaarPart

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec GaussSum CellLoss CubeMono
open LibPoly (ev addP mulC mulP ev_addP ev_mulC ev_mulP ev_cons AllZ Dist allZ_of_roots)
open LinkIntegral (pwR)
open SU2Char (cN)

/-! ## the coefficient of t -/

def alt : List Q → List Q
  | [] => []
  | c :: p => c :: mulC ratR (ratR.neg ratR.one) (alt p)

theorem ev_alt (t : Q) : ∀ p, ev ratR (alt p) t = ev ratR p (ratR.neg t)
  | [] => rfl
  | c :: p => by
    show ratR.add c (ratR.mul t (ev ratR (mulC ratR (ratR.neg ratR.one) (alt p)) t)) = ratR.add c (ratR.mul (ratR.neg t) (ev ratR p (ratR.neg t)))
    rw [ev_mulC, ev_alt t p]
    lib_ring

theorem len_mulC (c : Q) : ∀ p : List Q, (mulC ratR c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (len_mulC c p)

theorem len_addP : ∀ p q : List Q, (addP ratR p q).length ≤ p.length + q.length
  | [], q => Nat.le_of_eq (Nat.zero_add _).symm
  | _ :: _, [] => Nat.le_refl _
  | a :: p, b :: q => by
    have h := len_addP p q
    show (addP ratR p q).length + 1 ≤ (p.length + 1) + (q.length + 1)
    refine Nat.le_trans (Nat.succ_le_succ h) (Nat.succ_le_succ ?_)
    lib_nat_le

theorem len_mulP (q : List Q) : ∀ p : List Q, (mulP ratR p q).length ≤ p.length * (q.length + 1)
  | [] => Nat.zero_le _
  | a :: p => by
    have h := len_mulP q p
    refine Nat.le_trans (len_addP _ _) ?_
    rw [len_mulC]
    show q.length + ((mulP ratR p q).length + 1) ≤ (p.length + 1) * (q.length + 1)
    rw [Nat.succ_mul]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ h) _) (Nat.le_of_eq (by lib_nat))

/-- the numbers n − 1, …, 0 -/
def pts : Nat → List Q
  | 0 => []
  | n + 1 => cN ratR n :: pts n

theorem len_pts : ∀ n, (pts n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_pts n)

theorem mem_pts (x : Q) : ∀ n, x ∈ pts n → ∃ i d, n = i + d + 1 ∧ x = cN ratR i
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => exact ⟨n, 0, rfl, rfl⟩
    | tail _ h =>
      obtain ⟨i, d, e, hx⟩ := mem_pts x n h
      exact ⟨i, d + 1, congrArg Nat.succ e, hx⟩

theorem dist_pts : ∀ n, Dist (pts n)
  | 0 => trivial
  | n + 1 => ⟨fun b hb e => by
      obtain ⟨i, d, en, hx⟩ := mem_pts b n hb
      have q : cN ratR (d + 1) = ratR.zero := by
        have a : ratR.add (cN ratR i) (cN ratR (d + 1)) = cN ratR i := by
          rw [← SU2Char.cN_add]
          exact ((congrArg (cN ratR) (show i + (d + 1) = n from en.symm)).trans e.symm).trans hx
        have c : cN ratR (d + 1) = ratR.add (ratR.add (cN ratR i) (cN ratR (d + 1))) (ratR.neg (cN ratR i)) := by
          generalize cN ratR (d + 1) = x
          generalize cN ratR i = y
          lib_ring
        rw [c, a]
        exact ratR.add_neg _
      have o : ratO.le ratR.one (cN ratR (d + 1)) := by
        show ratO.le ratR.one (ratR.add ratR.one (cN ratR d))
        exact of_cert ratR ratO _ _ _ (B2Box.cN_nn ratR ratO LimLe.one_pos.1 d) (by
          generalize cN ratR d = x
          lib_ring)
      exact (HomPos.pos_ge _ o).2 q, dist_pts n⟩

/-- **an even polynomial has no term t** -/
theorem coe (a b : Q) (r : List Q) (h : ∀ t, ev ratR (a :: b :: r) t = ev ratR (a :: b :: r) (ratR.neg t)) : b = ratR.zero := by
  have z : ∀ t, ev ratR (addP ratR (a :: b :: r) (mulC ratR (ratR.neg ratR.one) (alt (a :: b :: r)))) t = ratR.zero := fun t => by
    rw [ev_addP, ev_mulC, ev_alt, ← h t]
    generalize ev ratR (a :: b :: r) t = x
    lib_ring
  have q := allZ_of_roots ratR LibRat.rat_noZD (pts _) _ (dist_pts _) (Nat.le_of_eq (len_pts _).symm) (fun t _ => z t)
  have e : ratR.add b (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.neg ratR.one) b)) = ratR.zero := q.2.1
  have f : ratR.add b b = ratR.zero := by
    rw [← e]
    lib_ring
  have i : ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one)) = ratR.one := mul_invQ _ LimLe.two_pos.2
  have g : b = ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one))) b := by
    rw [i]
    exact (ratR.one_mul _).symm
  rw [g]
  have j : ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (invQ (ratR.add ratR.one ratR.one))) b = ratR.mul (invQ (ratR.add ratR.one ratR.one)) (ratR.add b b) := by
    generalize invQ (ratR.add ratR.one ratR.one) = x
    lib_ring
  rw [j, f]
  generalize invQ (ratR.add ratR.one ratR.one) = x
  lib_ring

/-! ## sums -/

section
variable {A : Type} (w : A → Q) (l : List A) (φ : Q → A → A)

def hd : List Q → Q
  | [] => ratR.zero
  | c :: _ => c
def tl : List Q → List Q
  | [] => []
  | _ :: p => p

theorem ev_ht (t : Q) : ∀ p, ev ratR p t = ratR.add (hd p) (ratR.mul t (ev ratR (tl p) t))
  | [] => by
    show ratR.zero = ratR.add ratR.zero (ratR.mul t ratR.zero)
    lib_ring
  | _ :: _ => rfl

theorem len_tl (n : Nat) : ∀ p : List Q, p.length ≤ n + 1 → (tl p).length ≤ n
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.le_of_succ_le_succ h

/-- the sums of the coefficients -/
def Ic : Nat → (A → List Q) → List Q
  | 0, _ => []
  | n + 1, c => I ratR w l (fun u => hd (c u)) :: Ic n (fun u => tl (c u))

theorem I_0 : I ratR w l (fun _ => ratR.zero) = ratR.zero := by
  have a : I ratR w l (fun _ => ratR.zero) = ratR.mul ratR.zero (I ratR w l (fun _ => ratR.zero)) := by
    rw [← I_c]
    refine I_cg ratR w l _ _ (fun _ => ?_)
    lib_ring
  rw [a]
  generalize I ratR w l (fun _ => ratR.zero) = x
  lib_ring

theorem ev_Ic (t : Q) : ∀ (n : Nat) (c : A → List Q), (∀ u, (c u).length ≤ n) → ev ratR (Ic w l n c) t = I ratR w l (fun u => ev ratR (c u) t)
  | 0, c, h => by
    refine Eq.trans (I_0 w l).symm (I_cg ratR w l _ _ (fun u => ?_))
    rw [LibPoly.le_zero_nil (h u)]
    rfl
  | n + 1, c, h => by
    show ratR.add _ (ratR.mul t (ev ratR (Ic w l n (fun u => tl (c u))) t)) = _
    rw [ev_Ic t n _ (fun u => len_tl n _ (h u)), ← I_c, ← I_ad]
    exact I_cg ratR w l _ _ (fun u => (ev_ht t (c u)).symm)

/-- 1 + t² -/
def dn (t : Q) : Q := ratR.add ratR.one (ratR.mul t t)

/-- **f along the moves, with the derivative D** -/
def Ex (m : Nat) (f D : A → Q) : Prop := ∃ (n : Nat) (r : A → List Q), (∀ u, (r u).length ≤ n) ∧
  ∀ t u, ratR.mul (pwR ratR (dn t) m) (f (φ t u)) = ev ratR (f u :: D u :: r u) t

/-- **the sum of a derivative is 0** -/
theorem part (m : Nat) (f D : A → Q) (h : Ex φ m f D) (inv : ∀ t, I ratR w l (fun u => f (φ t u)) = I ratR w l f) : I ratR w l D = ratR.zero := by
  obtain ⟨n, r, hr, e⟩ := h
  have b : ∀ t, ev ratR (Ic w l (n + 2) (fun u => f u :: D u :: r u)) t = ratR.mul (pwR ratR (dn t) m) (I ratR w l f) := fun t => by
    rw [ev_Ic w l t (n + 2) (fun u => f u :: D u :: r u) (fun u => Nat.succ_le_succ (Nat.succ_le_succ (hr u))), ← inv t, ← I_c]
    exact I_cg ratR w l _ _ (fun u => (e t u).symm)
  refine coe (I ratR w l f) (I ratR w l D) (Ic w l n r) (fun t => (b t).trans (Eq.trans ?_ (b (ratR.neg t)).symm))
  have d : dn (ratR.neg t) = dn t := by
    show ratR.add ratR.one (ratR.mul (ratR.neg t) (ratR.neg t)) = ratR.add ratR.one (ratR.mul t t)
    lib_ring
  rw [d]

/-! ## the derivation -/

theorem ex_cg (m : Nat) (f f' D D' : A → Q) (h : Ex φ m f D) (a : ∀ u, f u = f' u) (b : ∀ u, D u = D' u) : Ex φ m f' D' := by
  obtain ⟨n, r, hr, e⟩ := h
  refine ⟨n, r, hr, fun t u => ?_⟩
  rw [← a, ← a, ← b]
  exact e t u

theorem pw_add (x : Q) (m : Nat) : ∀ k, pwR ratR x (m + k) = ratR.mul (pwR ratR x m) (pwR ratR x k)
  | 0 => by
    show pwR ratR x m = ratR.mul (pwR ratR x m) ratR.one
    lib_ring
  | k + 1 => by
    show ratR.mul (pwR ratR x (m + k)) x = ratR.mul (pwR ratR x m) (ratR.mul (pwR ratR x k) x)
    rw [pw_add x m k]
    lib_ring

/-- **products** -/
theorem ex_mul (m m' : Nat) (f f' D D' : A → Q) (h : Ex φ m f D) (h' : Ex φ m' f' D') :
    Ex φ (m + m') (fun u => ratR.mul (f u) (f' u)) (fun u => ratR.add (ratR.mul (f u) (D' u)) (ratR.mul (D u) (f' u))) := by
  obtain ⟨n, r, hr, e⟩ := h
  obtain ⟨n', r', hr', e'⟩ := h'
  refine ⟨n' + (n' + 1 + n * (n' + 2 + 1)), fun u => addP ratR (mulC ratR (f u) (r' u)) (addP ratR (ratR.mul (D u) (D' u) :: mulC ratR (D u) (r' u)) (mulP ratR (r u) (f' u :: D' u :: r' u))), fun u => ?_, fun t u => ?_⟩
  · refine Nat.le_trans (len_addP _ _) (Nat.add_le_add ?_ (Nat.le_trans (len_addP _ _) (Nat.add_le_add ?_ ?_)))
    · rw [len_mulC]
      exact hr' u
    · show (mulC ratR (D u) (r' u)).length + 1 ≤ n' + 1
      rw [len_mulC]
      exact Nat.succ_le_succ (hr' u)
    · exact Nat.le_trans (len_mulP _ _) (Nat.mul_le_mul (hr u) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (hr' u)))))
  · have a : ratR.mul (pwR ratR (dn t) (m + m')) (ratR.mul (f (φ t u)) (f' (φ t u))) =
        ratR.mul (ratR.mul (pwR ratR (dn t) m) (f (φ t u))) (ratR.mul (pwR ratR (dn t) m') (f' (φ t u))) := by
      rw [pw_add]
      generalize pwR ratR (dn t) m = x
      generalize pwR ratR (dn t) m' = y
      generalize f (φ t u) = z
      generalize f' (φ t u) = v
      lib_ring
    refine a.trans ?_
    rw [e, e']
    show ratR.mul (ev ratR (f u :: D u :: r u) t) (ev ratR (f' u :: D' u :: r' u) t) = ev ratR (ratR.mul (f u) (f' u) :: ratR.add (ratR.mul (f u) (D' u)) (ratR.mul (D u) (f' u)) ::
      addP ratR (mulC ratR (f u) (r' u)) (addP ratR (ratR.mul (D u) (D' u) :: mulC ratR (D u) (r' u)) (mulP ratR (r u) (f' u :: D' u :: r' u)))) t
    repeat (first | rw [ev_cons] | rw [ev_addP] | rw [ev_mulC] | rw [ev_mulP])
    generalize ev ratR (r u) t = x
    generalize ev ratR (r' u) t = y
    generalize f u = p
    generalize f' u = p'
    generalize D u = q
    generalize D' u = q'
    lib_ring

theorem ex_one1 : Ex φ 1 (fun _ => ratR.one) (fun _ => ratR.zero) := ⟨1, fun _ => [ratR.one], fun _ => Nat.le_refl _, fun t u => by
  show ratR.mul (ratR.mul ratR.one (ratR.add ratR.one (ratR.mul t t))) ratR.one =
    ratR.add ratR.one (ratR.mul t (ratR.add ratR.zero (ratR.mul t (ratR.add ratR.one (ratR.mul t ratR.zero)))))
  lib_ring⟩

/-- the constant 1 over any power -/
theorem ex_one : ∀ m, Ex φ m (fun _ => ratR.one) (fun _ => ratR.zero)
  | 0 => ⟨0, fun _ => [], fun _ => Nat.le_refl _, fun t u => by
    show ratR.mul ratR.one ratR.one = ratR.add ratR.one (ratR.mul t (ratR.add ratR.zero (ratR.mul t ratR.zero)))
    lib_ring⟩
  | m + 1 => ex_cg φ _ _ _ _ _ (ex_mul φ m 1 _ _ _ _ (ex_one m) (ex_one1 φ)) (fun _ => by
      show ratR.mul ratR.one ratR.one = ratR.one
      lib_ring) (fun _ => by
      show ratR.add (ratR.mul ratR.one ratR.zero) (ratR.mul ratR.zero ratR.one) = ratR.zero
      lib_ring)

/-- a multiple -/
theorem ex_smul (m : Nat) (c : Q) (f D : A → Q) (h : Ex φ m f D) : Ex φ m (fun u => ratR.mul c (f u)) (fun u => ratR.mul c (D u)) := by
  obtain ⟨n, r, hr, e⟩ := h
  refine ⟨n, fun u => mulC ratR c (r u), fun u => Nat.le_trans (Nat.le_of_eq (len_mulC _ _)) (hr u), fun t u => ?_⟩
  have a : ratR.mul (pwR ratR (dn t) m) (ratR.mul c (f (φ t u))) = ratR.mul c (ratR.mul (pwR ratR (dn t) m) (f (φ t u))) := by
    generalize pwR ratR (dn t) m = x
    generalize f (φ t u) = y
    lib_ring
  refine a.trans ?_
  rw [e]
  exact (ev_mulC ratR c t (f u :: D u :: r u)).symm

theorem ex_c (m : Nat) (c : Q) : Ex φ m (fun _ => c) (fun _ => ratR.zero) := ex_cg φ _ _ _ _ _ (ex_smul φ m c _ _ (ex_one φ m)) (fun _ => by
    show ratR.mul c ratR.one = c
    lib_ring) (fun _ => by
    show ratR.mul c ratR.zero = ratR.zero
    lib_ring)

/-- a higher power -/
theorem ex_up (m k : Nat) (f D : A → Q) (h : Ex φ m f D) : Ex φ (m + k) f D := ex_cg φ _ _ _ _ _ (ex_mul φ m k _ _ _ _ h (ex_one φ k)) (fun u => by
    show ratR.mul (f u) ratR.one = f u
    generalize f u = x
    lib_ring) (fun u => by
    show ratR.add (ratR.mul (f u) ratR.zero) (ratR.mul (D u) ratR.one) = D u
    generalize f u = x
    generalize D u = y
    lib_ring)

/-- **sums** -/
theorem ex_add (m m' : Nat) (f f' D D' : A → Q) (h : Ex φ m f D) (h' : Ex φ m' f' D') :
    Ex φ (m + m') (fun u => ratR.add (f u) (f' u)) (fun u => ratR.add (D u) (D' u)) := by
  obtain ⟨n, r, hr, e⟩ := ex_up φ m m' f D h
  have h2 := ex_up φ m' m f' D' h'
  rw [Nat.add_comm m' m] at h2
  obtain ⟨n', r', hr', e'⟩ := h2
  refine ⟨n + n', fun u => addP ratR (r u) (r' u), fun u => Nat.le_trans (len_addP _ _) (Nat.add_le_add (hr u) (hr' u)), fun t u => ?_⟩
  have a : ratR.mul (pwR ratR (dn t) (m + m')) (ratR.add (f (φ t u)) (f' (φ t u))) =
      ratR.add (ratR.mul (pwR ratR (dn t) (m + m')) (f (φ t u))) (ratR.mul (pwR ratR (dn t) (m + m')) (f' (φ t u))) := by
    generalize pwR ratR (dn t) (m + m') = x
    generalize f (φ t u) = y
    generalize f' (φ t u) = z
    lib_ring
  refine a.trans ?_
  rw [e, e']
  exact (ev_addP ratR t (f u :: D u :: r u) (f' u :: D' u :: r' u)).symm

/-- **integration by parts** -/
theorem byp (m m' : Nat) (f f' D D' : A → Q) (h : Ex φ m f D) (h' : Ex φ m' f' D')
    (inv : ∀ t, I ratR w l (fun u => ratR.mul (f (φ t u)) (f' (φ t u))) = I ratR w l (fun u => ratR.mul (f u) (f' u))) :
    I ratR w l (fun u => ratR.mul (D u) (f' u)) = ratR.neg (I ratR w l (fun u => ratR.mul (f u) (D' u))) := by
  have p := part w l φ _ _ _ (ex_mul φ m m' f f' D D' h h') inv
  rw [I_ad] at p
  revert p
  generalize I ratR w l (fun u => ratR.mul (D u) (f' u)) = x
  generalize I ratR w l (fun u => ratR.mul (f u) (D' u)) = y
  intro p
  have q : x = ratR.add (ratR.add y x) (ratR.neg y) := by lib_ring
  rw [q, p]
  exact ratR.zero_add _
end

end HaarPart
#print axioms HaarPart.ev_alt
#print axioms HaarPart.len_mulC
#print axioms HaarPart.len_addP
#print axioms HaarPart.len_mulP
#print axioms HaarPart.len_pts
#print axioms HaarPart.mem_pts
#print axioms HaarPart.dist_pts
#print axioms HaarPart.coe
#print axioms HaarPart.ev_ht
#print axioms HaarPart.len_tl
#print axioms HaarPart.I_0
#print axioms HaarPart.ev_Ic
#print axioms HaarPart.part
#print axioms HaarPart.ex_cg
#print axioms HaarPart.pw_add
#print axioms HaarPart.ex_mul
#print axioms HaarPart.ex_one1
#print axioms HaarPart.ex_one
#print axioms HaarPart.ex_smul
#print axioms HaarPart.ex_c
#print axioms HaarPart.ex_up
#print axioms HaarPart.ex_add
#print axioms HaarPart.byp
