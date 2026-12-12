/-
  lib/TlatTrace2.lean — T46 shared library: the trace from Gamma_0(N p) to Gamma_0(N) on lattice functions,
  p prime with p ∤ N (given as N u − p v = 1). With c = N u (so c ≡ 1 mod p) the p + 1 coset representatives are
    Rep 0 = I,  Rep (j+1) = L_j = [[1, j], [c, c j + 1]]   (j < p; bottom rows ≡ (0, 1) and (1, j + 1) mod p),
  and (Tr f)(ω) = Σ_{i<p+1} f(Rep i ω). Right multiplication by γ ∈ Gamma_0(N) permutes the cosets: Rep i γ and
  Rep k lie in the same Gamma_0(N p)-coset exactly when p divides the cross product of their bottom rows.
    cross_adj, rel_g0            p | cross(bot A, bot B) (A, B ∈ Gamma_0(N)) ⇒ A B⁻¹ ∈ Gamma_0(N p) and A = (A B⁻¹) B
    count                        a bottom row (x, y) of a det-1 matrix matches exactly one representative
    tr2_inv                      Tr f is Gamma_0(N)-invariant when f is Gamma_0(N p)-invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrace

namespace LibTlatTrace2
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice
  LibGamma0 LibTlatTrace

/-- The representative L_j = [[1, j], [c, c j + 1]]. -/
def L (c j : Int) : M2 Int := ⟨Z.one, j, c, Z.add (Z.mul c j) Z.one⟩

/-- The p + 1 representatives: I, then L_j. -/
def Rep (c : Int) : Nat → M2 Int
  | 0 => id2 Z
  | j + 1 => L c (j : Int)

/-- Cross product of two rows. -/
def cross (x y : Int × Int) : Int := Z.add (Z.mul x.1 y.2) (Z.neg (Z.mul x.2 y.1))

/-- Bottom row. -/
def bot (M : M2 Int) : Int × Int := (M.m10, M.m11)

theorem rep_g0 (N u : Int) : ∀ i, G0 Z N (Rep (Z.mul N u) i)
  | 0 => g0_one Z N
  | j + 1 => ⟨by show Z.add (Z.mul Z.one (Z.add (Z.mul (Z.mul N u) (j : Int)) Z.one)) (Z.neg (Z.mul (j : Int) (Z.mul N u))) = Z.one
                 lib_ring, u, rfl⟩

theorem det_rep (c : Int) : ∀ i, det2 Z (Rep c i) = Z.one
  | 0 => by show Z.add (Z.mul Z.one Z.one) (Z.neg (Z.mul Z.zero Z.zero)) = Z.one; lib_ring
  | j + 1 => by show Z.add (Z.mul Z.one (Z.add (Z.mul c (j : Int)) Z.one)) (Z.neg (Z.mul (j : Int) c)) = Z.one; lib_ring

/-- N | x, P | x and N u − P v = 1 give N P | x. -/
theorem dv_both (N P u v x : Int) (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul P v)) = Z.one)
    (hN : dv Z N x) (hP : dv Z P x) : dv Z (Z.mul N P) x := by
  obtain ⟨a, ha⟩ := hN
  obtain ⟨b, hb⟩ := hP
  subst ha
  refine ⟨Z.add (Z.mul u b) (Z.neg (Z.mul v a)), ?_⟩
  calc Z.mul N a = Z.mul (Z.mul N a) (Z.add (Z.mul N u) (Z.neg (Z.mul P v))) := by rw [h1]; lib_ring
    _ = Z.add (Z.mul (Z.mul N u) (Z.mul N a)) (Z.neg (Z.mul (Z.mul N P) (Z.mul v a))) := by lib_ring
    _ = Z.add (Z.mul (Z.mul N u) (Z.mul P b)) (Z.neg (Z.mul (Z.mul N P) (Z.mul v a))) := by rw [hb]
    _ = _ := by lib_ring

/-- The lower-left entry of A adj(B) is the cross product of the bottom rows. -/
theorem cross_adj : ∀ A B : M2 Int, (mmul Z A (adj2 Z B)).m10 = cross (bot A) (bot B)
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩ => by simp only [mmul, adj2, cross, bot]; lib_ring

theorem adj_cancel : ∀ A B : M2 Int, det2 Z B = Z.one → mmul Z (mmul Z A (adj2 Z B)) B = A
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, h => by
    have h' : Z.add (Z.mul b0 b3) (Z.neg (Z.mul b1 b2)) = Z.one := h
    apply m2_ext
    · show Z.add (Z.mul (Z.add (Z.mul a0 b3) (Z.mul a1 (Z.neg b2))) b0) (Z.mul (Z.add (Z.mul a0 (Z.neg b1)) (Z.mul a1 b0)) b2) = a0
      rw [show Z.add (Z.mul (Z.add (Z.mul a0 b3) (Z.mul a1 (Z.neg b2))) b0) (Z.mul (Z.add (Z.mul a0 (Z.neg b1)) (Z.mul a1 b0)) b2)
        = Z.mul a0 (Z.add (Z.mul b0 b3) (Z.neg (Z.mul b1 b2))) by lib_ring, h']; lib_ring
    · show Z.add (Z.mul (Z.add (Z.mul a0 b3) (Z.mul a1 (Z.neg b2))) b1) (Z.mul (Z.add (Z.mul a0 (Z.neg b1)) (Z.mul a1 b0)) b3) = a1
      rw [show Z.add (Z.mul (Z.add (Z.mul a0 b3) (Z.mul a1 (Z.neg b2))) b1) (Z.mul (Z.add (Z.mul a0 (Z.neg b1)) (Z.mul a1 b0)) b3)
        = Z.mul a1 (Z.add (Z.mul b0 b3) (Z.neg (Z.mul b1 b2))) by lib_ring, h']; lib_ring
    · show Z.add (Z.mul (Z.add (Z.mul a2 b3) (Z.mul a3 (Z.neg b2))) b0) (Z.mul (Z.add (Z.mul a2 (Z.neg b1)) (Z.mul a3 b0)) b2) = a2
      rw [show Z.add (Z.mul (Z.add (Z.mul a2 b3) (Z.mul a3 (Z.neg b2))) b0) (Z.mul (Z.add (Z.mul a2 (Z.neg b1)) (Z.mul a3 b0)) b2)
        = Z.mul a2 (Z.add (Z.mul b0 b3) (Z.neg (Z.mul b1 b2))) by lib_ring, h']; lib_ring
    · show Z.add (Z.mul (Z.add (Z.mul a2 b3) (Z.mul a3 (Z.neg b2))) b1) (Z.mul (Z.add (Z.mul a2 (Z.neg b1)) (Z.mul a3 b0)) b3) = a3
      rw [show Z.add (Z.mul (Z.add (Z.mul a2 b3) (Z.mul a3 (Z.neg b2))) b1) (Z.mul (Z.add (Z.mul a2 (Z.neg b1)) (Z.mul a3 b0)) b3)
        = Z.mul a3 (Z.add (Z.mul b0 b3) (Z.neg (Z.mul b1 b2))) by lib_ring, h']; lib_ring

/-- **Same coset**: if A, B ∈ Gamma_0(N) and p | cross(bot A, bot B) then A adj(B) ∈ Gamma_0(N p). -/
theorem rel_g0 (N P u v : Int) (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul P v)) = Z.one) {A B : M2 Int}
    (hA : G0 Z N A) (hB : G0 Z N B) (hx : dv Z P (cross (bot A) (bot B))) :
    G0 Z (Z.mul N P) (mmul Z A (adj2 Z B)) := by
  have hm := g0_mul Z N hA (g0_adj Z N hB)
  refine ⟨hm.1, dv_both N P u v _ h1 hm.2 ?_⟩
  rw [cross_adj]; exact hx

/-- The cross product of rows moved by γ: cross(x γ, y) = − cross(y adj γ, x). -/
theorem cross_move : ∀ A B G : M2 Int,
    cross (bot (mmul Z A G)) (bot B) = Z.neg (cross (bot (mmul Z B (adj2 Z G))) (bot A))
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩ => by simp only [mmul, adj2, cross, bot]; lib_ring

theorem idvB_neg (n : Nat) (hn : 0 < n) (e : Int) : LibIntDvdB.idvB n (Z.neg e) = LibIntDvdB.idvB n e := by
  cases h : LibIntDvdB.idvB n e with
  | true =>
    obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h
    exact LibIntDvdB.idvB_complete n hn _ ⟨Z.neg k, by rw [hk]; lib_ring⟩
  | false =>
    cases h2 : LibIntDvdB.idvB n (Z.neg e) with
    | false => rfl
    | true =>
      obtain ⟨k, hk⟩ := LibIntDvdB.idvB_sound _ _ h2
      exact absurd ⟨Z.neg k, by
        rw [show e = Z.neg (Z.neg e) by lib_ring, hk]; lib_ring⟩ (LibIntDvdB.idvB_false n hn e h)

/-- Which representative a row (x, y) matches. -/
def relv (q : Nat) (c : Int) (x y : Int) (i : Nat) : Bool :=
  LibIntDvdB.idvB (q + 2) (cross (x, y) (bot (Rep c i)))

section
variable {V : Type} (K : CRing V)

/-- **Counting**: a row (x, y) with a x' − b y' = 1 form (a y − b x = 1) matches exactly one representative. -/
theorem count (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (x y a b : Int) (hd : Z.add (Z.mul a y) (Z.neg (Z.mul b x)) = Z.one) :
    sum (toSemi K) (fun i => indK (toSemi K) (relv q (Z.mul N u) x y i)) (rng (q + 3)) = K.one := by
  have hp : 0 < q + 2 := Nat.zero_lt_succ _
  have hc : Z.mul N u = Z.add Z.one (Z.mul ((q + 2 : Nat) : Int) v) := by
    rw [show Z.mul N u = Z.add (Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v))) (Z.mul ((q + 2 : Nat) : Int) v) by lib_ring, h1]
  -- the j-th non-identity entry: x (c j + 1) − y c = x (j + 1) − y + p v (x j − y)
  have ej : ∀ j : Nat, cross (x, y) (bot (Rep (Z.mul N u) (j + 1)))
      = Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.neg y))
          (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y)))) := fun j => by
    show Z.add (Z.mul x (Z.add (Z.mul (Z.mul N u) (j : Int)) Z.one)) (Z.neg (Z.mul y (Z.mul N u))) = _
    rw [hc]; lib_ring
  rw [sum_first K (fun i => indK (toSemi K) (relv q (Z.mul N u) x y i)) (q + 2)]
  have e0 : relv q (Z.mul N u) x y 0 = LibIntDvdB.idvB (q + 2) x := by
    unfold relv; exact congrArg (LibIntDvdB.idvB (q + 2)) (by show Z.add (Z.mul x Z.one) (Z.neg (Z.mul y Z.zero)) = x; lib_ring)
  rw [e0]
  cases hx : LibIntDvdB.idvB (q + 2) x with
  | true =>
    obtain ⟨s, hs⟩ := LibIntDvdB.idvB_sound _ _ hx
    -- p ∤ y, so no L_j matches
    have hz : ∀ j, j ∈ rng (q + 2) → indK (toSemi K) (relv q (Z.mul N u) x y (j + 1)) = K.zero := fun j _ => by
      cases hr : relv q (Z.mul N u) x y (j + 1) with
      | false => rfl
      | true =>
        exfalso
        have hr' := LibIntDvdB.idvB_sound _ _ hr
        unfold relv at hr'
        rw [ej] at hr'
        obtain ⟨t, ht⟩ := hr'
        generalize hm : (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))) = m at ht
        have hy : y = Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t)) := by
          calc y = Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.mul ((q + 2 : Nat) : Int) m))
                (Z.neg (Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.neg y)) (Z.mul ((q + 2 : Nat) : Int) m))) := by lib_ring
            _ = Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.mul ((q + 2 : Nat) : Int) m)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) t)) := by rw [ht]
            _ = Z.add (Z.add (Z.mul (Z.mul ((q + 2 : Nat) : Int) s) (Z.add (j : Int) Z.one)) (Z.mul ((q + 2 : Nat) : Int) m)) (Z.neg (Z.mul ((q + 2 : Nat) : Int) t)) := by rw [hs]
            _ = _ := by lib_ring
        refine not_dvd_small q 1 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
          ⟨Z.add (Z.mul a (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t))) (Z.neg (Z.mul b s)), ?_⟩
        show ((1 : Nat) : Int) = Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.mul a (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t))) (Z.neg (Z.mul b s)))
        calc ((1 : Nat) : Int) = Z.add (Z.mul a y) (Z.neg (Z.mul b x)) := by rw [hd]; rfl
          _ = Z.add (Z.mul a (Z.mul ((q + 2 : Nat) : Int) (Z.add (Z.add (Z.mul s (Z.add (j : Int) Z.one)) m) (Z.neg t))))
                (Z.neg (Z.mul b (Z.mul ((q + 2 : Nat) : Int) s))) := by rw [← hy, ← hs]
          _ = _ := by lib_ring
    rw [sum_ext_mem (toSemi K) _ (fun _ => (toSemi K).zero) (rng (q + 2)) hz, sum_zero (toSemi K)]
    show K.add K.one K.zero = K.one; lib_ring
  | false =>
    have hnx : ¬ LibGcd.IDv ((q + 2 : Nat) : Int) x := fun h => LibIntDvdB.idvB_false (q + 2) hp x hx h
    obtain ⟨w, s, hs⟩ := LibChi11.inv_mod (p := q + 2) hP hnx
    have hs' : Z.add (Z.mul w x) (Z.neg Z.one) = Z.mul ((q + 2 : Nat) : Int) s := hs
    obtain ⟨k, B, hB, hk⟩ := LibHeckeRep.red_b (Z.add (Z.mul w y) (Z.neg Z.one)) (q + 2) hp
    have pt : ∀ j, j ∈ rng (q + 2) → indK (toSemi K) (relv q (Z.mul N u) x y (j + 1))
        = indK (toSemi K) (decide (j = B)) := fun j hj => by
      have hj' := LibBinom.mem_rng hj
      cases hr : relv q (Z.mul N u) x y (j + 1) with
      | true =>
        have hr' := LibIntDvdB.idvB_sound _ _ hr
        unfold relv at hr; rw [ej] at hr'
        obtain ⟨r, hr2⟩ := hr'
        have e : j = B := LibGamma0Coset.diff_zero (q + 2) j B hj' hB
          ⟨Z.add (Z.add (Z.neg (Z.mul (Z.add (j : Int) Z.one) s)) (Z.mul w (Z.add r (Z.neg (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))))))) (Z.neg k), by
            rw [← hk]
            calc Z.add (j : Int) (Z.neg (Z.add (Z.add (Z.mul w y) (Z.neg Z.one)) (Z.mul k ((q + 2 : Nat) : Int))))
                = Z.add (Z.add (Z.neg (Z.mul (Z.add (j : Int) Z.one) (Z.add (Z.mul w x) (Z.neg Z.one))))
                    (Z.mul w (Z.add (Z.add (Z.add (Z.mul x (Z.add (j : Int) Z.one)) (Z.neg y))
                      (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y)))))
                      (Z.neg (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))))))))
                  (Z.neg (Z.mul k ((q + 2 : Nat) : Int))) := by lib_ring
              _ = _ := by rw [hs', hr2]; lib_ring⟩
        rw [e, decide_eq_true rfl]
      | false =>
        rw [decide_eq_false (fun e => ?_)]
        subst e
        unfold relv at hr
        refine absurd ?_ (LibIntDvdB.idvB_false (q + 2) hp _ hr)
        rw [ej]
        refine ⟨Z.add (Z.add (Z.mul s y) (Z.mul x k)) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y))), ?_⟩
        have hj1 : Z.add (j : Int) Z.one = Z.add (Z.mul w y) (Z.mul k ((q + 2 : Nat) : Int)) := by
          rw [show Z.add (j : Int) Z.one = Z.add (Z.add (j : Int) Z.one) Z.zero by lib_ring, ← hk]; lib_ring
        rw [hj1]
        calc _ = Z.add (Z.add (Z.mul (Z.add (Z.mul w x) (Z.neg Z.one)) y) (Z.mul x (Z.mul k ((q + 2 : Nat) : Int))))
              (Z.mul ((q + 2 : Nat) : Int) (Z.mul v (Z.add (Z.mul x (j : Int)) (Z.neg y)))) := by lib_ring
          _ = _ := by rw [hs']; lib_ring
    rw [sum_ext_mem (toSemi K) _ _ (rng (q + 2)) pt, onehot_rng (toSemi K) B (q + 2) hB]
    show K.add K.zero K.one = K.one; lib_ring

/-- The trace from Gamma_0(N p) to Gamma_0(N), p = q + 2, c = N u. -/
def Tr2 (q : Nat) (c : Int) (f : V × V → V) (ω : V × V) : V :=
  sum (toSemi K) (fun i => f (actC K (Rep c i) ω)) (rng (q + 3))

/-- **The trace of a Gamma_0(N p)-invariant function is Gamma_0(N)-invariant** (p prime, N u − p v = 1). -/
theorem tr2_inv (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (G : M2 Int) (hG : G0 Z N G) (ω : V × V) :
    Tr2 K q (Z.mul N u) f (actC K G ω) = Tr2 K q (Z.mul N u) f ω := by
  have hp : 0 < q + 2 := Nat.zero_lt_succ _
  unfold Tr2
  rw [sum_ext (toSemi K) _ (fun i => f (actC K (mmul Z (Rep (Z.mul N u) i) G) ω)) (fun i => by rw [actC_mul])]
  refine rel_sum (toSemi K)
    (fun i k => LibIntDvdB.idvB (q + 2) (cross (bot (mmul Z (Rep (Z.mul N u) i) G)) (bot (Rep (Z.mul N u) k))))
    (rng (q + 3)) (rng (q + 3)) _ _ (fun i _ => ?_) (fun k _ => ?_) (fun i k hr => ?_)
  · -- each representative times G matches one representative
    have hd := (g0_mul Z N (rep_g0 N u i) hG).1
    exact count K q hP N u v h1 _ _ (mmul Z (Rep (Z.mul N u) i) G).m00 (mmul Z (Rep (Z.mul N u) i) G).m01
      (by have hd' : Z.add (Z.mul (mmul Z (Rep (Z.mul N u) i) G).m00 (mmul Z (Rep (Z.mul N u) i) G).m11)
            (Z.neg (Z.mul (mmul Z (Rep (Z.mul N u) i) G).m01 (mmul Z (Rep (Z.mul N u) i) G).m10)) = Z.one := hd
          exact hd')
  · -- each representative is matched once: move G to the other side
    have hd := (g0_mul Z N (rep_g0 N u k) (g0_adj Z N hG)).1
    rw [sum_ext (toSemi K) _ (fun i => indK (toSemi K) (relv q (Z.mul N u)
        (bot (mmul Z (Rep (Z.mul N u) k) (adj2 Z G))).1 (bot (mmul Z (Rep (Z.mul N u) k) (adj2 Z G))).2 i)) (fun i => by
      show indK (toSemi K) (LibIntDvdB.idvB (q + 2) (cross (bot (mmul Z (Rep (Z.mul N u) i) G)) (bot (Rep (Z.mul N u) k)))) = _
      rw [cross_move, idvB_neg (q + 2) hp]; rfl)]
    exact count K q hP N u v h1 _ _ (mmul Z (Rep (Z.mul N u) k) (adj2 Z G)).m00 (mmul Z (Rep (Z.mul N u) k) (adj2 Z G)).m01
      (by have hd' : Z.add (Z.mul (mmul Z (Rep (Z.mul N u) k) (adj2 Z G)).m00 (mmul Z (Rep (Z.mul N u) k) (adj2 Z G)).m11)
            (Z.neg (Z.mul (mmul Z (Rep (Z.mul N u) k) (adj2 Z G)).m01 (mmul Z (Rep (Z.mul N u) k) (adj2 Z G)).m10)) = Z.one := hd
          exact hd')
  · -- matched representatives give the same value
    have hM := rel_g0 N ((q + 2 : Nat) : Int) u v h1 (g0_mul Z N (rep_g0 N u i) hG) (rep_g0 N u k)
      (LibIntDvdB.idvB_sound _ _ hr)
    show f (actC K (mmul Z (Rep (Z.mul N u) i) G) ω) = f (actC K (Rep (Z.mul N u) k) ω)
    rw [← adj_cancel (mmul Z (Rep (Z.mul N u) i) G) (Rep (Z.mul N u) k) (det_rep _ k), actC_mul, hf _ hM]
end

end LibTlatTrace2

#print axioms LibTlatTrace2.rep_g0
#print axioms LibTlatTrace2.det_rep
#print axioms LibTlatTrace2.dv_both
#print axioms LibTlatTrace2.cross_adj
#print axioms LibTlatTrace2.adj_cancel
#print axioms LibTlatTrace2.rel_g0
#print axioms LibTlatTrace2.cross_move
#print axioms LibTlatTrace2.idvB_neg
#print axioms LibTlatTrace2.count
#print axioms LibTlatTrace2.tr2_inv
