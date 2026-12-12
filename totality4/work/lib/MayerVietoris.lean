/-
  lib/MayerVietoris.lean — T46 shared library: the Mayer–Vietoris short sequence C → A ⊕ B → D in matrix form
  (vectors of A ⊕ B are concatenations vcat na a b of lib/CohDirectSum).
    hcat n A B        side-by-side block matrix [A | B] (A has n columns)
    vstk m A B        stacked block matrix [A ; B] (A has m rows)
    mvec_hcat         [A | B](a ⊕ b) = A a + B b
    mvec_vstk         [A ; B] c = A c ⊕ B c
    vcat_split        w = w|[0,n) ⊕ w|[n,…)
    mv_comp           r1 j1 = r2 j2  ⇒  [r1 | −r2] [j1 ; j2] = 0
    mv_exact_mid      if (a, b) with r1 a = r2 b always comes from C (the pullback property), then
                      ker [r1 | −r2] ⊆ im [j1 ; j2]: the middle of the sequence is exact
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CohDirectSum

namespace LibMayerVietoris
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap LibCohDirectSum

variable {R : Type} (K : CRing R)

def hcat (n : Nat) (A B : Nat → Nat → R) : Nat → Nat → R := fun i j => cond (Nat.blt j n) (A i j) (B i (j - n))
def vstk (m : Nat) (A B : Nat → Nat → R) : Nat → Nat → R := fun i j => cond (Nat.blt i m) (A i j) (B (i - m) j)

/-- **[A | B](a ⊕ b) = A a + B b.** -/
theorem mvec_hcat (n n' : Nat) (A B : Nat → Nat → R) (a b : Nat → R) (i : Nat) :
    mvec (toSemi K) (n + n') (hcat n A B) (vcat n a b) i
      = K.add (mvec (toSemi K) n A a i) (mvec (toSemi K) n' B b i) := by
  show sum (toSemi K) (fun j => K.mul (hcat n A B i j) (vcat n a b j)) (rng (n + n')) = _
  rw [sum_rng_add]
  rw [sum_ext_mem (toSemi K) (fun j => K.mul (hcat n A B i j) (vcat n a b j))
      (fun j => K.mul (A i j) (a j)) (rng n) (fun j hj => by
        have hj' := LibBinom.mem_rng hj
        show K.mul (cond (Nat.blt j n) (A i j) (B i (j - n))) (vcat n a b j) = _
        rw [blt_t j n hj', vcat_lo n a b j hj']; rfl)]
  rw [sum_ext (toSemi K) (fun j => K.mul (hcat n A B i (n + j)) (vcat n a b (n + j)))
      (fun j => K.mul (B i j) (b j)) (fun j => by
        show K.mul (cond (Nat.blt (n + j) n) (A i (n + j)) (B i (n + j - n))) (vcat n a b (n + j)) = _
        rw [blt_f _ _ (not_lt_add n j), add_sub_self, vcat_hi]; rfl)]
  rfl

/-- **[A ; B] c = A c ⊕ B c.** -/
theorem mvec_vstk (m n : Nat) (A B : Nat → Nat → R) (c : Nat → R) (i : Nat) :
    mvec (toSemi K) n (vstk m A B) c i = vcat m (mvec (toSemi K) n A c) (mvec (toSemi K) n B c) i := by
  show sum (toSemi K) (fun j => K.mul (cond (Nat.blt i m) (A i j) (B (i - m) j)) (c j)) (rng n)
    = cond (Nat.blt i m) (mvec (toSemi K) n A c i) (mvec (toSemi K) n B c (i - m))
  cases Nat.blt i m <;> rfl

theorem vcat_split (n : Nat) (w : Nat → R) (i : Nat) : vcat n w (fun j => w (n + j)) i = w i := by
  cases Nat.decLt i n with
  | isTrue h => exact vcat_lo n w _ i h
  | isFalse h =>
    show cond (Nat.blt i n) (w i) (w (n + (i - n))) = w i
    rw [blt_f i n h, sub_add_c n i (le_of_not_lt' n i h)]; rfl

/-- **The composite C → A ⊕ B → D vanishes.** `r2'` acts as −r2. -/
theorem mv_comp (nc na nb nd : Nat) (j1 j2 r1 r2 r2' : Nat → Nat → R)
    (hneg : ∀ y i, mvec (toSemi K) nb r2' y i = K.neg (mvec (toSemi K) nb r2 y i))
    (hsq : ∀ c i, i < nd → mvec (toSemi K) na r1 (mvec (toSemi K) nc j1 c) i
      = mvec (toSemi K) nb r2 (mvec (toSemi K) nc j2 c) i)
    (c : Nat → R) :
    Ker K nd (na + nb) (hcat na r1 r2') (mvec (toSemi K) nc (vstk na j1 j2) c) := fun i hi => by
  rw [mvec_congr K (na + nb) (hcat na r1 r2') _ (vcat na (mvec (toSemi K) nc j1 c) (mvec (toSemi K) nc j2 c))
      (fun k _ => mvec_vstk K na nc j1 j2 c k) i,
    mvec_hcat, hneg, hsq c i hi]
  lib_ring

/-- **Exactness in the middle.** -/
theorem mv_exact_mid (nc na nb nd : Nat) (j1 j2 r1 r2 r2' : Nat → Nat → R)
    (hneg : ∀ y i, mvec (toSemi K) nb r2' y i = K.neg (mvec (toSemi K) nb r2 y i))
    (pull : ∀ a b, (∀ i, i < nd → mvec (toSemi K) na r1 a i = mvec (toSemi K) nb r2 b i) →
      ∃ c, VEq na (mvec (toSemi K) nc j1 c) a ∧ VEq nb (mvec (toSemi K) nc j2 c) b)
    (w : Nat → R) (hw : Ker K nd (na + nb) (hcat na r1 r2') w) :
    Img K (na + nb) nc (vstk na j1 j2) w := by
  have e : ∀ i, i < nd → mvec (toSemi K) na r1 w i = mvec (toSemi K) nb r2 (fun j => w (na + j)) i := fun i hi => by
    have h0 := hw i hi
    rw [mvec_congr K (na + nb) (hcat na r1 r2') w (vcat na w (fun j => w (na + j)))
      (fun k _ => (vcat_split na w k).symm) i, mvec_hcat, hneg] at h0
    have q : mvec (toSemi K) na r1 w i
        = K.add (K.add (mvec (toSemi K) na r1 w i) (K.neg (mvec (toSemi K) nb r2 (fun j => w (na + j)) i)))
            (mvec (toSemi K) nb r2 (fun j => w (na + j)) i) := by lib_ring
    rw [q, h0]; lib_ring
  obtain ⟨c, h1, h2⟩ := pull w (fun j => w (na + j)) e
  refine ⟨c, fun i hi => ?_⟩
  rw [mvec_vstk, ← vcat_split na w i]
  exact cat_eq na nb _ _ _ _ h1 h2 i hi

end LibMayerVietoris

#print axioms LibMayerVietoris.mvec_hcat
#print axioms LibMayerVietoris.mvec_vstk
#print axioms LibMayerVietoris.vcat_split
#print axioms LibMayerVietoris.mv_comp
#print axioms LibMayerVietoris.mv_exact_mid
