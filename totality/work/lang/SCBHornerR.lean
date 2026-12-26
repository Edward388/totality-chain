/-
  lang/SCBHornerR — SC_MAP step S11-B5r: the Horner form of the Lefschetz decomposition (lang/SCBLefDecR.lsumR,
  v = p_0 + L (p_1 + L (p_2 + …))) as the explicit sum v = Σ_(t<T) L^t p_t used by lang/SCBSepGen.lefB_of_eig
  (sumV of lang/SCBLag). With pt ps t the t-th vector of the list (zero past the end):
      Σ_(t<n+1) w_t = w_0 + Σ_(t<n) w_(t+1)                         (sumV_shift)
      L (Σ_t w_t) = Σ_t L w_t                                         (L_sumV)
      lsumR ps = Σ_(t < length ps) L^t (pt ps t)                      (horner_sum)
    pt, sumV_shift, L_sumV, horner_sum
  Lean 4 core plus lang/SCBPrimKillR; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBPrimKillR

namespace SCBHornerR

open DetChain LibRing SCBLag SCBStringR SCBLefDecR

section
variable {R : Type} (K : CRing R)

/-- the t-th vector of the list, zero past the end. -/
def pt : List (Nat → R) → Nat → Nat → R
  | [], _ => fun _ => K.zero
  | p :: _, 0 => p
  | _ :: ps, t + 1 => pt ps t

theorem sumV_shift (w : Nat → Nat → R) : ∀ n k, sumV K w (n + 1) k = K.add (w 0 k) (sumV K (fun t => w (t + 1)) n k)
  | 0, k => by
    show K.add K.zero (w 0 k) = K.add (w 0 k) K.zero
    lib_ring
  | n + 1, k => by
    show K.add (sumV K w (n + 1) k) (w (n + 1) k) = K.add (w 0 k) (K.add (sumV K (fun t => w (t + 1)) n k) (w (n + 1) k))
    rw [sumV_shift w n k]
    lib_ring

/-- **L commutes with finite sums.** -/
theorem L_sumV (L : (Nat → R) → Nat → R) (hL : Lin1 K L) (w : Nat → Nat → R) :
    ∀ n i, L (sumV K w n) i = sumV K (fun t j => L (w t) j) n i
  | 0, i => zero_map K L hL (sumV K w 0) (fun _ => rfl) i
  | n + 1, i => by
    show L (fun k => K.add (sumV K w n k) (w n k)) i = K.add (sumV K (fun t j => L (w t) j) n i) (L (w n) i)
    rw [hL.1 (sumV K w n) (w n) i, L_sumV L hL w n i]

/-- **the Horner sum is the sum of the L^t p_t.** -/
theorem horner_sum (L : (Nat → R) → Nat → R) (hL : Lin1 K L) :
    ∀ (ps : List (Nat → R)) i, lsumR K L ps i = sumV K (fun t => itR L t (pt K ps t)) ps.length i
  | [], _ => rfl
  | p :: ps, i =>
    calc lsumR K L (p :: ps) i = K.add (p i) (L (lsumR K L ps) i) := rfl
      _ = K.add (p i) (L (sumV K (fun t => itR L t (pt K ps t)) ps.length) i) := by
          rw [hL.2.2 _ _ (horner_sum L hL ps) i]
      _ = K.add (p i) (sumV K (fun t j => L (itR L t (pt K ps t)) j) ps.length i) := by
          rw [L_sumV K L hL]
      _ = sumV K (fun t => itR L t (pt K (p :: ps) t)) (ps.length + 1) i :=
          (sumV_shift K (fun t => itR L t (pt K (p :: ps) t)) ps.length i).symm

end

end SCBHornerR

#print axioms SCBHornerR.pt
#print axioms SCBHornerR.sumV_shift
#print axioms SCBHornerR.L_sumV
#print axioms SCBHornerR.horner_sum
