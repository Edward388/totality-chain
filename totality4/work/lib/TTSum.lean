/-
  lib/TTSum.lean — T46 shared library: closed forms of the pair sums of the Turán family.

    F l p q    = q(n+1−p) ê_{p+1}ê_{q+2} − p(n+1−q) ê_{q+1}ê_{p+2}        (n = |l|)
    PS_TT      Σ_{i<j}(x_i−x_j)² TT(x∖{x_i,x_j}) p q = F x p q            (all p, q)
    SS_TT      Σ_i (t−x_i)² TT(l∖x_i) (p+1) (q+1) = G t l p q   (G = F(t::l) − F − t(F + F) − t²F, the one-sided part)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TTFam
import lib.PairSumL

namespace LibTTSum
open DetChain LibRing LibTTFam LibPairSumL

variable {R : Type} (K : CRing R)

def F (l : List R) (p q : Nat) : R :=
  K.add (K.mul (K.mul (castN K q) (K.add (K.add (castN K l.length) K.one) (K.neg (castN K p)))) (K.mul (eh K l (p + 1)) (eh K l (q + 2))))
    (K.neg (K.mul (K.mul (castN K p) (K.add (K.add (castN K l.length) K.one) (K.neg (castN K q)))) (K.mul (eh K l (q + 1)) (eh K l (p + 2)))))

def G (t : R) (l : List R) (p q : Nat) : R :=
  K.add (F K (t :: l) (p + 1) (q + 1)) (K.neg (K.add (F K l (p + 1) (q + 1))
    (K.add (K.mul t (K.add (F K l p (q + 1)) (F K l (p + 1) q))) (K.mul (K.mul t t) (F K l p q)))))

theorem SS_zero (t : R) : ∀ (l : List R) (Φ : List R → R), (∀ o, Φ o = K.zero) → SS K Φ t l = K.zero
  | [], _, _ => rfl
  | b :: l, Φ, h => by
    show K.add (K.mul _ (Φ l)) (SS K (fun o => Φ (b :: o)) t l) = K.zero
    rw [h l, SS_zero t l _ (fun o => h (b :: o))]; lib_ring

theorem SS_split (t c : R) (l : List R) (p q : Nat) :
    SS K (fun o => TT K (c :: o) (p + 1) (q + 1)) t l
      = K.add (SS K (fun o => TT K o (p + 1) (q + 1)) t l)
          (K.add (K.mul c (K.add (SS K (fun o => TT K o p (q + 1)) t l) (SS K (fun o => TT K o (p + 1) q) t l)))
            (K.mul (K.mul c c) (SS K (fun o => TT K o p q) t l))) := by
  rw [SS_congr K t l _ _ (fun o => TT_cons K c o p q), SS_add, SS_add, SS_smul, SS_smul, SS_add]

theorem G_nil (t : R) (p q : Nat) : G K t [] p q = K.zero := by
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;>
  · unfold G F
    simp only [eh, castN, List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd]
    lib_ring

theorem SS_TT0 (t : R) (l : List R) (q : Nat) : SS K (fun o => TT K o 0 q) t l = K.zero :=
  SS_zero K t l _ (fun o => TT_left0 K o q)

theorem SS_TT0' (t : R) (l : List R) (p : Nat) : SS K (fun o => TT K o p 0) t l = K.zero :=
  SS_zero K t l _ (fun o => TT_right0 K o p)

/-- **One-sided sums of the Turán family.** -/
theorem SS_TT (t : R) : ∀ (l : List R) (p q : Nat), SS K (fun o => TT K o (p + 1) (q + 1)) t l = G K t l p q
  | [], p, q => (G_nil K t p q).symm
  | c :: l, p, q => by
    show K.add (K.mul (K.mul (K.add t (K.neg c)) (K.add t (K.neg c))) (TT K l (p + 1) (q + 1)))
      (SS K (fun o => TT K (c :: o) (p + 1) (q + 1)) t l) = _
    rw [SS_split, SS_TT t l p q]
    rcases p with _ | p <;> rcases q with _ | q
    · simp only [SS_TT0, SS_TT0']
      unfold G F TT
      simp only [eh, eh_zero, eh_one, castN, List.length_cons, Nat.add_assoc, Nat.reduceAdd]
      lib_ring
    · simp only [SS_TT0]
      rw [SS_TT t l 0 q]
      unfold G F TT
      simp only [eh, eh_zero, eh_one, castN, List.length_cons, Nat.add_assoc, Nat.reduceAdd]
      lib_ring
    · simp only [SS_TT0']
      rw [SS_TT t l p 0]
      unfold G F TT
      simp only [eh, eh_zero, eh_one, castN, List.length_cons, Nat.add_assoc, Nat.reduceAdd]
      lib_ring
    · rw [SS_TT t l p (q + 1), SS_TT t l (p + 1) q, SS_TT t l p q]
      unfold G F TT
      simp only [eh, eh_zero, eh_one, castN, List.length_cons, Nat.add_assoc, Nat.reduceAdd]
      lib_ring

theorem PS_zero : ∀ (l : List R) (Φ : List R → R), (∀ o, Φ o = K.zero) → PS K Φ l = K.zero
  | [], _, _ => rfl
  | t :: l, Φ, h => by
    show K.add (SS K Φ t l) (PS K (fun o => Φ (t :: o)) l) = K.zero
    rw [SS_zero K t l Φ h, PS_zero l _ (fun o => h (t :: o))]; lib_ring

theorem F_left0 (l : List R) (q : Nat) : F K l 0 q = K.zero := by
  unfold F; simp only [Nat.zero_add, eh_one, castN]; lib_ring

theorem F_right0 (l : List R) (p : Nat) : F K l p 0 = K.zero := by
  unfold F; simp only [Nat.zero_add, eh_one, castN]; lib_ring

theorem F_nil (p q : Nat) : F K [] p q = K.zero := by
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;>
  · unfold F
    simp only [eh, castN, List.length_nil, Nat.add_assoc, Nat.reduceAdd]
    lib_ring

/-- **Pair sums of the Turán family**: Σ_{i<j}(x_i−x_j)² TT(x∖{x_i,x_j}) p q = q(n+1−p)ê_{p+1}ê_{q+2} − p(n+1−q)ê_{q+1}ê_{p+2}. -/
theorem PS_TT : ∀ (l : List R) (p q : Nat), PS K (fun o => TT K o p q) l = F K l p q
  | [], p, q => (F_nil K p q).symm
  | t :: l, 0, q => by
    rw [PS_zero K (t :: l) _ (fun o => TT_left0 K o q), F_left0]
  | t :: l, p + 1, 0 => by
    rw [PS_zero K (t :: l) _ (fun o => TT_right0 K o (p + 1)), F_right0]
  | t :: l, p + 1, q + 1 => by
    show K.add (SS K (fun o => TT K o (p + 1) (q + 1)) t l) (PS K (fun o => TT K (t :: o) (p + 1) (q + 1)) l) = _
    rw [SS_TT, PS_congr K l _ _ (fun o => TT_cons K t o p q), PS_add, PS_add, PS_smul, PS_smul, PS_add,
      PS_TT l (p + 1) (q + 1), PS_TT l p (q + 1), PS_TT l (p + 1) q, PS_TT l p q]
    unfold G
    lib_ring

end LibTTSum

#print axioms LibTTSum.SS_split
#print axioms LibTTSum.G_nil
#print axioms LibTTSum.SS_TT
#print axioms LibTTSum.PS_TT

#print axioms LibTTSum.SS_zero
#print axioms LibTTSum.SS_TT0
#print axioms LibTTSum.SS_TT0'
#print axioms LibTTSum.PS_zero
#print axioms LibTTSum.F_left0
#print axioms LibTTSum.F_right0
#print axioms LibTTSum.F_nil
