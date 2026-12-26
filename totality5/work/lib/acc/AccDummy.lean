/-
  lib/acc/AccDummy.lean — T46 shared library, P vs NP cell 5' (round 598, Yu ladder Y4k2). The dummy variable y of Yu's
  Theorem 7: K[x_0..x_{N-1}]/(x_i^2) embeds in K[x_0..x_N]/(x_i^2) as f -> (f, 0) (emb), y = x_N, and projection to
  the first component is a ring map back (ig_down). For u and Vs, the list Y = (u + y) :: Vs (with the N-th coordinate
  cleared) has ms_i(Y) >= a_i whenever ms_i(Vs) >= aV_i >= a_i and ms_i(u :: Vs) + 1 >= a_i (msY: a subspace of Y
  either avoids y and lies in span(Vs), or meets y and projects injectively into span(u :: Vs) with one more support
  point). With A(n-1, k) in N + 1 variables this gives: if deg G <= k and G u P = 0 for P = prod_{v in Vs} v^2, then G
  lies in the ideal of span(u :: Vs) (dummy).
    pair_eq, zx, uy, zxL, emb, zx_agree, uy_agree, zx_at, uy_at, zxL_len, zxL_mem, lin_zx, lin_uy, emb_mul, PS_zxL,
    emb_ps_zero, inSp_down, ig_down, lcF_zxL, lcF_Y, lcF_Y_at, lcF_zero_of, y_in, inSp_Y_down, indepY, msY, degLe_emb,
    dummy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIGSum
namespace LibAccDummy
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst pairRing beq_self')
open LibAccTopDeg (degLe degLe_zero)
open LibAccALMTop (lin one_eq0)
open LibAccThm5Lin (Fld zeroAt lin_congr cst_zero)
open LibAccVecSp (lcF InSp inSp_lcF inSp_trans lcF_inSp)
open LibAccEch2 (Indep lcF_vanish)
open LibAccQG (PS)
open LibAccMS (anyNZ suppL MS IG ig_mono anyNZ_false)
open LibAccMask (beq_false_of_lt)
open LibAccBtoA (AS)

variable {R : Type} {K : CRing R}

theorem pair_eq {X : Type} {a b c d : X} (h1 : a = c) (h2 : b = d) : (a, b) = (c, d) := by rw [h1, h2]

def zx (K : CRing R) (N : Nat) (v : Nat → R) : Nat → R := zeroAt K v N

def uy (K : CRing R) (N : Nat) (u : Nat → R) : Nat → R := fun t => cond (Nat.beq t N) K.one (u t)

def zxL (K : CRing R) (N : Nat) : List (Nat → R) → List (Nat → R)
  | [] => []
  | v :: L => zx K N v :: zxL K N L

def emb (K : CRing R) (N : Nat) (f : Sq R N) : Sq R (N + 1) := (f, (sqR K N).zero)

theorem zx_agree (N : Nat) (v : Nat → R) (j : Nat) (hj : j < N) : zx K N v j = v j := by
  show cond (Nat.beq j N) K.zero (v j) = v j; rw [beq_false_of_lt hj]; rfl

theorem uy_agree (N : Nat) (u : Nat → R) (j : Nat) (hj : j < N) : uy K N u j = u j := by
  show cond (Nat.beq j N) K.one (u j) = u j; rw [beq_false_of_lt hj]; rfl

theorem zx_at (N : Nat) (v : Nat → R) : zx K N v N = K.zero := by
  show cond (Nat.beq N N) K.zero (v N) = K.zero; rw [beq_self']; rfl

theorem uy_at (N : Nat) (u : Nat → R) : uy K N u N = K.one := by
  show cond (Nat.beq N N) K.one (u N) = K.one; rw [beq_self']; rfl

theorem zxL_len (N : Nat) : ∀ L : List (Nat → R), (zxL K N L).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (zxL_len N L)

theorem zxL_mem (N : Nat) : ∀ (L : List (Nat → R)) w, w ∈ zxL K N L → ∃ v, v ∈ L ∧ w = zx K N v
  | [], _, h => nomatch h
  | v :: L, w, h => by
    cases h with
    | head => exact ⟨v, List.Mem.head L, rfl⟩
    | tail _ h2 => obtain ⟨v', hv', he⟩ := zxL_mem N L w h2; exact ⟨v', List.Mem.tail v hv', he⟩

theorem lin_zx (N : Nat) (v : Nat → R) : lin K (zx K N v) (N + 1) = emb K N (lin K v N) := by
  show (lin K (zx K N v) N, cst K (zx K N v N) N) = (lin K v N, (sqR K N).zero)
  rw [zx_at, cst_zero, lin_congr K N (zx K N v) v (fun j hj => zx_agree N v j hj)]

theorem lin_uy (N : Nat) (u : Nat → R) : lin K (uy K N u) (N + 1) = (lin K u N, (sqR K N).one) := by
  show (lin K (uy K N u) N, cst K (uy K N u N) N) = (lin K u N, (sqR K N).one)
  rw [uy_at, ← one_eq0, lin_congr K N (uy K N u) u (fun j hj => uy_agree N u j hj)]

theorem emb_mul (N : Nat) (a b : Sq R N) :
    (sqR K (N + 1)).mul (emb K N a) (emb K N b) = emb K N ((sqR K N).mul a b) := by
  let A := sqR K N
  show (A.mul a b, A.add (A.mul a A.zero) (A.mul A.zero b)) = (A.mul a b, A.zero)
  exact pair_eq rfl (by lib_ring)

theorem PS_zxL (N : Nat) : ∀ Vs : List (Nat → R), PS K (N + 1) (zxL K N Vs) = emb K N (PS K N Vs)
  | [] => rfl
  | v :: Vs => by
    show (sqR K (N + 1)).mul ((sqR K (N + 1)).mul (lin K (zx K N v) (N + 1)) (lin K (zx K N v) (N + 1))) (PS K (N + 1) (zxL K N Vs))
      = emb K N ((sqR K N).mul ((sqR K N).mul (lin K v N) (lin K v N)) (PS K N Vs))
    rw [lin_zx, PS_zxL N Vs, emb_mul, emb_mul]

theorem emb_ps_zero (N : Nat) (G : Sq R N) (u : Nat → R) (Vs : List (Nat → R))
    (hz : (sqR K N).mul ((sqR K N).mul G (lin K u N)) (PS K N Vs) = (sqR K N).zero) :
    (sqR K (N + 1)).mul (emb K N G) (PS K (N + 1) (uy K N u :: zxL K N Vs)) = (sqR K (N + 1)).zero := by
  let A := sqR K N
  let L := lin K u N
  let P := PS K N Vs
  show (sqR K (N + 1)).mul (emb K N G) ((sqR K (N + 1)).mul ((sqR K (N + 1)).mul (lin K (uy K N u) (N + 1)) (lin K (uy K N u) (N + 1)))
    (PS K (N + 1) (zxL K N Vs))) = _
  rw [lin_uy, PS_zxL]
  show (A.mul G (A.mul (A.mul L L) P), A.add (A.mul G (A.add (A.mul (A.mul L L) A.zero) (A.mul (A.add (A.mul L A.one) (A.mul A.one L)) P)))
    (A.mul A.zero (A.mul (A.mul L L) P))) = (A.zero, A.zero)
  refine pair_eq ?_ ?_
  · rw [show A.mul G (A.mul (A.mul L L) P) = A.mul (A.mul (A.mul G L) P) L by lib_ring, hz]; lib_ring
  · rw [show A.add (A.mul G (A.add (A.mul (A.mul L L) A.zero) (A.mul (A.add (A.mul L A.one) (A.mul A.one L)) P)))
        (A.mul A.zero (A.mul (A.mul L L) P)) = A.add (A.mul (A.mul G L) P) (A.mul (A.mul G L) P) by lib_ring, hz]; lib_ring

theorem inSp_down (N : Nat) (L : List (Nat → R)) (u : Nat → R) (h : InSp K (N + 1) L u) : InSp K N L u := by
  induction h with
  | zero => exact InSp.zero
  | gen v hv => exact InSp.gen v hv
  | add v w _ _ i1 i2 => exact InSp.add v w i1 i2
  | smul c v _ i1 => exact InSp.smul c v i1
  | congr v w _ he i1 => exact InSp.congr v w i1 (fun j hj => he j (Nat.lt_succ_of_lt hj))

/-- **Projection keeps ideal membership.** -/
theorem ig_down (N : Nat) (L : List (Nat → R)) (H : Sq R (N + 1)) (h : IG (K := K) (N + 1) L H) : IG (K := K) N L H.1 := by
  induction h with
  | zero => exact IG.zero
  | gen g u hu => exact IG.gen g.1 u (inSp_down N L u hu)
  | add x y _ _ i1 i2 => exact IG.add _ _ i1 i2

theorem lcF_zxL (N : Nat) (j : Nat) (hj : j < N) : ∀ (L : List (Nat → R)) (c : Nat → R), lcF K (zxL K N L) c j = lcF K L c j
  | [], _ => rfl
  | v :: L, c => by
    show K.add (K.mul (c 0) (zx K N v j)) (lcF K (zxL K N L) (fun i => c (i + 1)) j) = K.add (K.mul (c 0) (v j)) (lcF K L (fun i => c (i + 1)) j)
    rw [zx_agree N v j hj, lcF_zxL N j hj L]

theorem lcF_Y (N : Nat) (u : Nat → R) (Vs : List (Nat → R)) (c : Nat → R) (j : Nat) (hj : j < N) :
    lcF K (uy K N u :: zxL K N Vs) c j = lcF K (u :: Vs) c j := by
  show K.add (K.mul (c 0) (uy K N u j)) (lcF K (zxL K N Vs) (fun i => c (i + 1)) j) = K.add (K.mul (c 0) (u j)) (lcF K Vs (fun i => c (i + 1)) j)
  rw [uy_agree N u j hj, lcF_zxL N j hj]

theorem lcF_Y_at (N : Nat) (u : Nat → R) (Vs : List (Nat → R)) (c : Nat → R) :
    lcF K (uy K N u :: zxL K N Vs) c N = c 0 := by
  show K.add (K.mul (c 0) (uy K N u N)) (lcF K (zxL K N Vs) (fun i => c (i + 1)) N) = c 0
  rw [uy_at, lcF_vanish K N (zxL K N Vs) _ (fun v hv => by obtain ⟨v', _, he⟩ := zxL_mem N Vs v hv; rw [he]; exact zx_at N v')]
  lib_ring

theorem lcF_zero_of : ∀ (L : List (Nat → R)) (c : Nat → R) j, (∀ i, i < L.length → c i = K.zero) → lcF K L c j = K.zero
  | [], _, _, _ => rfl
  | v :: L, c, j, h => by
    show K.add (K.mul (c 0) (v j)) (lcF K L (fun i => c (i + 1)) j) = K.zero
    rw [h 0 (Nat.zero_lt_succ _), lcF_zero_of L (fun i => c (i + 1)) j (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]
    lib_ring

theorem y_in (N : Nat) (u : Nat → R) (Vs : List (Nat → R)) : ∀ v, v ∈ uy K N u :: zxL K N Vs → InSp K N (u :: Vs) v := by
  intro v hv
  cases hv with
  | head => exact InSp.congr _ _ (InSp.gen u (List.Mem.head Vs)) (fun j hj => (uy_agree N u j hj).symm)
  | tail _ h =>
    obtain ⟨v', hv', he⟩ := zxL_mem N Vs v h
    rw [he]; exact InSp.congr _ _ (InSp.gen v' (List.Mem.tail u hv')) (fun j hj => (zx_agree N v' j hj).symm)

theorem inSp_Y_down (N : Nat) (u : Nat → R) (Vs : List (Nat → R)) (w : Nat → R) (h : InSp K (N + 1) (uy K N u :: zxL K N Vs) w) :
    InSp K N (u :: Vs) w := inSp_trans K N _ _ (y_in N u Vs) w (inSp_down N _ w h)

theorem indepY (N : Nat) (u : Nat → R) (Vs : List (Nat → R)) (hi : Indep K N (u :: Vs)) :
    Indep K (N + 1) (uy K N u :: zxL K N Vs) := by
  intro c hc i hil
  have hil' : i < (u :: Vs).length := by
    have q : i < (zxL K N Vs).length + 1 := hil
    rw [zxL_len] at q; exact q
  exact hi c (fun j hj => (lcF_Y N u Vs c j hj).symm.trans (hc j (Nat.lt_succ_of_lt hj))) i hil'

theorem lt_succ_cases {j N : Nat} (hj : j < N + 1) : j < N ∨ j = N :=
  match Nat.le.dest (Nat.le_of_lt_succ hj) with
  | ⟨0, hk⟩ => Or.inr hk
  | ⟨k + 1, hk⟩ => Or.inl (Nat.le.intro ((Nat.succ_add j k).trans hk))

/-- **The support bound for Y.** -/
theorem msY (F : Fld K) (N : Nat) (a aV aU : Nat → Nat) (haV : ∀ i, 1 ≤ i → a i ≤ aV i) (haU : ∀ i, 1 ≤ i → a i ≤ aU i + 1)
    (u : Nat → R) (Vs : List (Nat → R)) (hi : Indep K N (u :: Vs)) (hmV : MS F N aV Vs) (hmU : MS F N aU (u :: Vs)) :
    MS F (N + 1) a (uy K N u :: zxL K N Vs) := by
  intro W hiW hW hl
  show a W.length ≤ suppL F.dz W N + cond (anyNZ F.dz W N) 1 0
  cases eN : anyNZ F.dz W N
  · have hz : ∀ w, w ∈ W → w N = K.zero := anyNZ_false F W N eN
    have hWV : ∀ w, w ∈ W → InSp K N Vs w := by
      intro w hw
      obtain ⟨c, hc⟩ := inSp_lcF K (N + 1) _ w (hW w hw)
      have c0 : c 0 = K.zero := by
        have q := hc N (Nat.lt_succ_self N)
        rw [lcF_Y_at] at q; rw [← q]; exact hz w hw
      refine InSp.congr _ _ (lcF_inSp K N Vs (fun i => c (i + 1))) (fun j hj => ?_)
      rw [hc j (Nat.lt_succ_of_lt hj), lcF_Y N u Vs c j hj]
      show lcF K Vs (fun i => c (i + 1)) j = K.add (K.mul (c 0) (u j)) (lcF K Vs (fun i => c (i + 1)) j)
      rw [c0]; lib_ring
    have hiN : Indep K N W := by
      intro d hd i hil
      exact hiW d (fun j hj => by
        cases lt_succ_cases hj with
        | inl h => exact hd j h
        | inr h => rw [h]; exact lcF_vanish K N W d hz) i hil
    exact Nat.le_trans (haV _ hl) (hmV W hiN hWV hl)
  · have hiN : Indep K N W := by
      intro d hd i hil
      refine hiW d (fun j hj => ?_) i hil
      obtain ⟨c, hc⟩ := inSp_lcF K (N + 1) _ _ (inSp_trans K (N + 1) _ W hW _ (lcF_inSp K (N + 1) W d))
      have hc0 : ∀ i, i < (u :: Vs).length → c i = K.zero :=
        hi c (fun j' hj' => (lcF_Y N u Vs c j' hj').symm.trans ((hc j' (Nat.lt_succ_of_lt hj')).symm.trans (hd j' hj')))
      rw [hc j hj]
      exact lcF_zero_of _ c j (fun i hi2 => by
        have q : i < (zxL K N Vs).length + 1 := hi2
        rw [zxL_len] at q; exact hc0 i q)
    exact Nat.le_trans (haU _ hl) (Nat.succ_le_succ (hmU W hiN (fun w hw => inSp_Y_down N u Vs w (hW w hw)) hl))

theorem degLe_emb (N : Nat) (G : Sq R N) : ∀ k, degLe K N G k → degLe K (N + 1) (emb K N G) k
  | 0, h => ⟨h, rfl⟩
  | k + 1, h => ⟨h, degLe_zero K N k⟩

/-- **The dummy variable step of Theorem 7.** -/
theorem dummy (F : Fld K) (N m k : Nat) (hA : AS F (N + 1) m k) (u : Nat → R) (Vs : List (Nat → R))
    (hl : Vs.length = m) (hi : Indep K N (u :: Vs)) (hmV : MS F N (fun i => 4 * i + 1 + 2 * k) Vs)
    (hmU : MS F N (fun i => 4 * i - 3 + 2 * k) (u :: Vs)) (G : Sq R N) (hG : degLe K N G k)
    (hz : (sqR K N).mul ((sqR K N).mul G (lin K u N)) (PS K N Vs) = (sqR K N).zero) : IG (K := K) N (u :: Vs) G := by
  have haV : ∀ i, 1 ≤ i → (fun i => 4 * i - 2 + 2 * k) i ≤ (fun i => 4 * i + 1 + 2 * k) i := by
    intro i hi1
    obtain ⟨j, hj⟩ := Nat.le.dest hi1
    rw [← hj, Nat.add_comm 1 j]
    exact Nat.add_le_add_right (Nat.add_le_add_left (by decide : 2 ≤ 5) (4 * j)) (2 * k)
  have haU : ∀ i, 1 ≤ i → (fun i => 4 * i - 2 + 2 * k) i ≤ (fun i => 4 * i - 3 + 2 * k) i + 1 := by
    intro i hi1
    obtain ⟨j, hj⟩ := Nat.le.dest hi1
    rw [← hj, Nat.add_comm 1 j]
    exact Nat.le_of_eq (Nat.add_right_comm (4 * j + 1) (2 * k) 1).symm
  have hY := hA (uy K N u :: zxL K N Vs) (by show (zxL K N Vs).length + 1 = m + 1; rw [zxL_len, hl])
    (indepY N u Vs hi) (msY F N _ _ _ haV haU u Vs hi hmV hmU) (emb K N G) (degLe_emb N G k hG) (emb_ps_zero N G u Vs hz)
  exact ig_mono N (u :: Vs) _ (y_in N u Vs) G (ig_down N _ _ hY)

end LibAccDummy

#print axioms LibAccDummy.pair_eq
#print axioms LibAccDummy.zx
#print axioms LibAccDummy.uy
#print axioms LibAccDummy.zxL
#print axioms LibAccDummy.emb
#print axioms LibAccDummy.zx_agree
#print axioms LibAccDummy.uy_agree
#print axioms LibAccDummy.zx_at
#print axioms LibAccDummy.uy_at
#print axioms LibAccDummy.zxL_len
#print axioms LibAccDummy.zxL_mem
#print axioms LibAccDummy.lin_zx
#print axioms LibAccDummy.lin_uy
#print axioms LibAccDummy.emb_mul
#print axioms LibAccDummy.PS_zxL
#print axioms LibAccDummy.emb_ps_zero
#print axioms LibAccDummy.inSp_down
#print axioms LibAccDummy.ig_down
#print axioms LibAccDummy.lcF_zxL
#print axioms LibAccDummy.lcF_Y
#print axioms LibAccDummy.lcF_Y_at
#print axioms LibAccDummy.lcF_zero_of
#print axioms LibAccDummy.y_in
#print axioms LibAccDummy.inSp_Y_down
#print axioms LibAccDummy.indepY
#print axioms LibAccDummy.lt_succ_cases
#print axioms LibAccDummy.msY
#print axioms LibAccDummy.degLe_emb
#print axioms LibAccDummy.dummy
