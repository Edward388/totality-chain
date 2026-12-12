/-
  ym/IsPoly — T45, G35b-2 (step D2h): "φ is a polynomial of degree ≤ N in s" (φ s = hev N c s 1 with c supported in
  [0, N]) and its closure: constants, raising the degree, sums, scalar multiples, multiplication by a linear form,
  finite sums over rng. With IdThm, a polynomial vanishing at the points vanishes everywhere (poly_zero).
  Lean 4 core only, no axioms.
-/
import ym.IdThmC
import ym.HomogT

namespace IsPoly

open DetChain LibRing LibSum Homog HomogId

variable {R : Type} (K : CRing R)

def IsPoly (N : Nat) (φ : R → R) : Prop := ∃ c : Nat → R, Supp K N c ∧ ∀ s, φ s = hev K N c s K.one

def cst (a : R) : Nat → R
  | 0 => a
  | _ + 1 => K.zero

theorem poly_const (a : R) : IsPoly K 0 (fun _ => a) := by
  refine ⟨cst K a, fun j => ?_, fun s => ?_⟩
  · show cst K a (0 + 1 + j) = K.zero; rw [show 0 + 1 + j = j + 1 by lib_nat]; rfl
  · show a = K.add (K.mul a (K.mul K.one K.one)) K.zero; lib_ring

theorem hev_raise (N : Nat) (c : Nat → R) (hc : Supp K N c) (s : R) : hev K (N + 1) c s K.one = hev K N c s K.one := by
  unfold hev
  rw [sum_rng_succ (toSemi K) _ (N + 1)]
  have z := hc 0
  rw [show N + 1 + 0 = N + 1 from rfl] at z
  rw [z]
  show K.add _ (K.mul K.zero _) = _
  have e : sum (toSemi K) (fun m => K.mul (c m) (K.mul (pw K s m) (pw K K.one (N + 1 - m)))) (rng (N + 1))
      = sum (toSemi K) (fun m => K.mul (c m) (K.mul (pw K s m) (pw K K.one (N - m)))) (rng (N + 1)) :=
    sum_ext (toSemi K) _ _ (fun m => by show K.mul _ (K.mul _ _) = K.mul _ (K.mul _ _); rw [pw_one, pw_one]) _
  rw [e]; lib_ring

theorem supp_raise (N : Nat) (c : Nat → R) (hc : Supp K N c) : Supp K (N + 1) c := fun j => by
  have := hc (j + 1); rw [show N + 1 + (j + 1) = N + 1 + 1 + j by lib_nat] at this; exact this

theorem poly_raise {N : Nat} {φ : R → R} (h : IsPoly K N φ) : IsPoly K (N + 1) φ := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨c, supp_raise K N c hc, fun s => by rw [e, hev_raise K N c hc]⟩

theorem poly_le {N : Nat} {φ : R → R} (h : IsPoly K N φ) : ∀ d, IsPoly K (N + d) φ
  | 0 => h
  | d + 1 => poly_raise K (poly_le h d)

theorem hev_add (N : Nat) (c d : Nat → R) (s : R) :
    hev K N (fun m => K.add (c m) (d m)) s K.one = K.add (hev K N c s K.one) (hev K N d s K.one) := by
  unfold hev; rw [← sum_addK]; apply sum_ext; intro m; show K.mul (K.add _ _) _ = K.add _ _; lib_ring

theorem poly_add {N : Nat} {φ ψ : R → R} (h1 : IsPoly K N φ) (h2 : IsPoly K N ψ) :
    IsPoly K N (fun s => K.add (φ s) (ψ s)) := by
  obtain ⟨c, hc, e1⟩ := h1; obtain ⟨d, hd, e2⟩ := h2
  refine ⟨fun m => K.add (c m) (d m), fun j => ?_, fun s => ?_⟩
  · show K.add (c _) (d _) = K.zero; rw [hc j, hd j]; lib_ring
  · show K.add (φ s) (ψ s) = _; rw [e1, e2, hev_add]

theorem poly_smul {N : Nat} {φ : R → R} (a : R) (h : IsPoly K N φ) : IsPoly K N (fun s => K.mul a (φ s)) := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨fun m => K.mul a (c m), fun j => ?_, fun s => ?_⟩
  · show K.mul a (c _) = K.zero; rw [hc j]; lib_ring
  · show K.mul a (φ s) = _; rw [e]; unfold hev; rw [HomogT.mul_sumK]
    apply sum_ext; intro m; show _ = K.mul (K.mul a (c m)) _; lib_ring

/-- multiplication by the linear form α s + β -/
theorem poly_lin {N : Nat} {φ : R → R} (α β : R) (h : IsPoly K N φ) :
    IsPoly K (N + 1) (fun s => K.mul (K.add (K.mul α s) β) (φ s)) := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨mulLin K c α β, supp_mulLin K N c hc α β, fun s => ?_⟩
  show K.mul (K.add (K.mul α s) β) (φ s) = _
  rw [hev_mulLin K N c (by have := hc 0; rw [show N + 1 + 0 = N + 1 from rfl] at this; exact this), e]
  show _ = K.mul _ (K.add (K.mul α s) (K.mul β K.one)); lib_ring

theorem poly_sum (N : Nat) (f : Nat → R → R) (hf : ∀ k, IsPoly K N (f k)) :
    ∀ l : List Nat, IsPoly K N (fun s => sum (toSemi K) (fun k => f k s) l)
  | [] => by
    have := poly_le K (poly_const K K.zero) N
    rw [show 0 + N = N by lib_nat] at this; exact this
  | k :: l => poly_add K (hf k) (poly_sum N f hf l)

/-- **a polynomial vanishing at the points of an IdThm vanishes everywhere** -/
theorem poly_zero {N : Nat} {φ : R → R} (pts : List R) (hI : IdThm K N pts) (h : IsPoly K N φ)
    (hz : ∀ x, x ∈ pts → φ x = K.zero) (s : R) : φ s = K.zero := by
  obtain ⟨c, hc, e⟩ := h
  have hall : ∀ m, m < N + 1 → c m = K.zero :=
    hI c (fun _ => K.zero) (fun x hx => by
      rw [← e, hz x hx]; unfold hev
      rw [show sum (toSemi K) (fun m => K.mul ((fun _ => K.zero) m) (K.mul (pw K x m) (pw K K.one (N - m)))) (rng (N + 1))
          = sum (toSemi K) (fun _ => K.zero) (rng (N + 1)) from
          sum_ext (toSemi K) _ _ (fun m => by show K.mul K.zero _ = K.zero; lib_ring) _]
      exact (sum_zero (toSemi K) _).symm)
  rw [e]; unfold hev
  rw [show sum (toSemi K) (fun m => K.mul (c m) (K.mul (pw K s m) (pw K K.one (N - m)))) (rng (N + 1))
      = sum (toSemi K) (fun _ => K.zero) (rng (N + 1)) from sum_ext_mem (toSemi K) _ _ (rng (N + 1))
        (fun m hm => by show K.mul (c m) _ = K.zero; rw [hall m (LibBinom.mem_rng hm)]; lib_ring)]
  exact sum_zero (toSemi K) _

end IsPoly

#print axioms IsPoly.poly_raise
#print axioms IsPoly.poly_add
#print axioms IsPoly.poly_lin
#print axioms IsPoly.poly_sum
#print axioms IsPoly.poly_zero
