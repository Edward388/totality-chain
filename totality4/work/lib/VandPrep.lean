/-
  lib/VandPrep.lean — T46 shared library, cycle 282: preparation for the Vandermonde determinant — the end of the coefficient list.

    addP_long      |q| ≤ |a| ⇒ addP (a ++ [x]) q = addP a q ++ [x]
    addP_snoc      |a| = |b| ⇒ addP (a ++ [x]) (b ++ [y]) = addP a b ++ [x + y]
    len_addP_eq    |p| = |q| ⇒ |addP p q| = |p|
    mulC_snoc      mulC c (a ++ [x]) = mulC c a ++ [c x]
    bas_snoc       bas l = b' ++ [1],  |b'| = |l|                 (Π (X − r) is monic)
    ev_snoc        ev (a ++ [x]) t = ev a t + x·t^|a|
    cl c n         [c 0, …, c (n−1)];  ev_cl: ev (cl c n) t = Σ_{j<n} c_j t^j
    poly_roots     NoZD, distinct xs (|xs| = n) all roots of Σ_{j≤n} c_j t^j ⇒ for all t, Σ c_j t^j = c_n Π (t − x)   (cycle 283)
  Lean 4 core only, no axioms.
-/
import lib.Interp

namespace LibVandPrep
open DetChain LibRing LibSum LibSemi LibPoly LibPolyFactor LibInterp

variable {R : Type} (K : CRing R)

theorem addP_long (x : R) : ∀ (a q : List R), q.length ≤ a.length → addP K (a ++ [x]) q = addP K a q ++ [x]
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [], _ => rfl
  | a0 :: a, q0 :: q, h => by
    show K.add a0 q0 :: addP K (a ++ [x]) q = K.add a0 q0 :: addP K a q ++ [x]
    rw [addP_long x a q (Nat.le_of_succ_le_succ h)]; rfl

theorem addP_snoc (x y : R) : ∀ (a b : List R), a.length = b.length → addP K (a ++ [x]) (b ++ [y]) = addP K a b ++ [K.add x y]
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | a0 :: a, b0 :: b, h => by
    show K.add a0 b0 :: addP K (a ++ [x]) (b ++ [y]) = K.add a0 b0 :: addP K a b ++ [K.add x y]
    rw [addP_snoc x y a b (Nat.succ.inj h)]; rfl

theorem len_addP_eq : ∀ (p q : List R), p.length = q.length → (addP K p q).length = p.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: p, _ :: q, h => by
    show (addP K p q).length + 1 = p.length + 1
    rw [len_addP_eq p q (Nat.succ.inj h)]

theorem mulC_snoc (c x : R) : ∀ a : List R, mulC K c (a ++ [x]) = mulC K c a ++ [K.mul c x]
  | [] => rfl
  | a0 :: a => by
    show K.mul c a0 :: mulC K c (a ++ [x]) = K.mul c a0 :: mulC K c a ++ [K.mul c x]
    rw [mulC_snoc c x a]; rfl

theorem bas_snoc : ∀ l : List R, ∃ b', bas K l = b' ++ [K.one] ∧ b'.length = l.length
  | [] => ⟨[], rfl, rfl⟩
  | r :: l => by
    obtain ⟨b', e, hl⟩ := bas_snoc l
    refine ⟨addP K (K.zero :: b') (mulC K (K.neg r) (b' ++ [K.one])), ?_, ?_⟩
    · show addP K (K.zero :: bas K l) (mulC K (K.neg r) (bas K l)) = _
      rw [e]
      exact addP_long K K.one (K.zero :: b') _ (by rw [len_mulC, LibEulerFF.len_app]; show b'.length + 1 ≤ b'.length + 1; exact Nat.le_refl _)
    · rw [len_addP_eq K _ _ (by rw [len_mulC, LibEulerFF.len_app]; rfl)]
      show b'.length + 1 = l.length + 1; rw [hl]

theorem ev_snoc (x t : R) : ∀ a : List R, ev K (a ++ [x]) t = K.add (ev K a t) (K.mul x (pw K t a.length))
  | [] => by show K.add x (K.mul t K.zero) = K.add K.zero (K.mul x K.one); lib_ring
  | a0 :: a => by
    show K.add a0 (K.mul t (ev K (a ++ [x]) t)) = K.add (K.add a0 (K.mul t (ev K a t))) (K.mul x (K.mul (pw K t a.length) t))
    rw [ev_snoc x t a]; lib_ring

def cl (c : Nat → R) (n : Nat) : List R := (rng n).map c

theorem len_cl (c : Nat → R) (n : Nat) : (cl c n).length = n := by
  unfold cl; rw [LibEulerFF.len_map]
  induction n with
  | zero => rfl
  | succ n ih => show (rng n ++ [n]).length = n + 1; rw [LibEulerFF.len_app, ih]; rfl

theorem cl_succ (c : Nat → R) (n : Nat) : cl c (n + 1) = cl c n ++ [c n] := by
  unfold cl; show (rng n ++ [n]).map c = _
  induction (rng n) with
  | nil => rfl
  | cons a l ih => show c a :: (l ++ [n]).map c = c a :: l.map c ++ [c n]; rw [ih]; rfl

theorem ev_cl (c : Nat → R) (t : R) : ∀ n, ev K (cl c n) t = sum (toSemi K) (fun j => K.mul (c j) (pw K t j)) (rng n)
  | 0 => rfl
  | n + 1 => by
    rw [cl_succ, ev_snoc, ev_cl c t n, len_cl, sum_rng_succ]; rfl

/-- **n roots ⇒ factorization.** -/
theorem poly_roots (hK : NoZD K) (c : Nat → R) (xs : List R) (hd : Dist xs)
    (hr : ∀ x, x ∈ xs → ev K (cl c (xs.length + 1)) x = K.zero) (t : R) :
    ev K (cl c (xs.length + 1)) t = K.mul (c xs.length) (prodX K t xs) := by
  obtain ⟨b', eb, hb⟩ := bas_snoc K xs
  let D' := addP K (cl c xs.length) (mulC K (K.neg (c xs.length)) b')
  have hD : ∀ s, ev K D' s = K.add (ev K (cl c (xs.length + 1)) s) (K.neg (K.mul (c xs.length) (prodX K s xs))) := by
    intro s
    have e1 : ev K (cl c (xs.length + 1)) s = K.add (ev K (cl c xs.length) s) (K.mul (c xs.length) (pw K s xs.length)) := by
      rw [cl_succ, ev_snoc, len_cl]
    have e2 : prodX K s xs = K.add (ev K b' s) (K.mul K.one (pw K s xs.length)) := by
      rw [← ev_bas K s xs, eb, ev_snoc, hb]
    show ev K (addP K (cl c xs.length) (mulC K (K.neg (c xs.length)) b')) s = _
    rw [ev_addP, ev_mulC, e1, e2]; lib_ring
  have hlen : D'.length ≤ xs.length :=
    len_addP_le K _ _ _ (by rw [len_cl]; exact Nat.le_refl _) (by rw [len_mulC, hb]; exact Nat.le_refl _)
  have hz : ∀ x, x ∈ xs → ev K D' x = K.zero := by
    intro x hx; rw [hD, hr x hx, LibDisc.prodX_root K x xs hx]; lib_ring
  have hA := allZ_of_roots K hK xs D' hd hlen hz
  have e := ev_allZ K D' hA t
  rw [hD] at e
  have : ev K (cl c (xs.length + 1)) t = K.add (K.add (ev K (cl c (xs.length + 1)) t) (K.neg (K.mul (c xs.length) (prodX K t xs)))) (K.mul (c xs.length) (prodX K t xs)) := by lib_ring
  rw [this, e]; lib_ring

end LibVandPrep

#print axioms LibVandPrep.addP_long
#print axioms LibVandPrep.addP_snoc
#print axioms LibVandPrep.bas_snoc
#print axioms LibVandPrep.ev_snoc
#print axioms LibVandPrep.ev_cl
#print axioms LibVandPrep.poly_roots

#print axioms LibVandPrep.len_addP_eq
#print axioms LibVandPrep.mulC_snoc
#print axioms LibVandPrep.len_cl
#print axioms LibVandPrep.cl_succ
