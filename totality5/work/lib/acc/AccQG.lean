/-
  lib/acc/AccQG.lean — T46 shared library, P vs NP cell 5' (round 586, Yu ladder Y4d). Products of linear forms from a
  span in K[x]/(x_i^2), char 3. QG B m is the ideal-like closure of products of at least m linear forms from span(B)
  (base: any g with m = 0; multiply by a form from span(B); sums; lowering m). Every element of QG (b :: B0) m splits as
  x0 + b x1 + b^2 x2 with x0, x1, x2 in QG B0 m, m-1, m-2 (decomp; uses b^3 = 0, lin_cube). Hence (qg_main):
  more than 2|B| factors give 0, and exactly 2|B| factors lie in the ideal of PS B = prod_{b in B} b^2.
  Consequences: ps_change (|W| = |B|, W in span(B) => PS W = g * PS B) and ps_kill (PS B * u = 0 for u in span(B)).
    cst_add, lin_add, lin_zero, lin_cube, PS, QG, qg_gmul, qg_pred, qg_mulp, sp_split, decomp, qg_main, ps_change, ps_kill
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccThm5Lin
import lib.acc.AccVecSp
namespace LibAccQG
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst)
open LibAccALMTop (lin)
open LibAccThm5Lin (lin_congr cst_zero three_sq lin_smul Fld)
open LibAccVecSp (lcF InSp inSp_lcF)

variable {R : Type} (K : CRing R)

theorem cst_add : ∀ n (a b : R), cst K (K.add a b) n = (sqR K n).add (cst K a n) (cst K b n)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show (cst K (K.add a b) n, (sqR K n).zero) = ((sqR K n).add (cst K a n) (cst K b n), (sqR K n).add (sqR K n).zero (sqR K n).zero)
    rw [cst_add n a b, (sqR K n).zero_add]

theorem lin_add (v w : Nat → R) : ∀ n, lin K (fun i => K.add (v i) (w i)) n = (sqR K n).add (lin K v n) (lin K w n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show (lin K (fun i => K.add (v i) (w i)) n, cst K (K.add (v n) (w n)) n)
      = ((sqR K n).add (lin K v n) (lin K w n), (sqR K n).add (cst K (v n) n) (cst K (w n) n))
    rw [lin_add v w n, cst_add]

theorem lin_zero : ∀ n, lin K (fun _ => K.zero) n = (sqR K n).zero
  | 0 => rfl
  | n + 1 => by
    show (lin K (fun _ => K.zero) n, cst K K.zero n) = ((sqR K n).zero, (sqR K n).zero)
    rw [lin_zero n, cst_zero]

/-- **Linear forms cube to zero in characteristic 3.** -/
theorem lin_cube (F : Fld K) (c : Nat → R) : ∀ n,
    (sqR K n).mul ((sqR K n).mul (lin K c n) (lin K c n)) (lin K c n) = (sqR K n).zero
  | 0 => by
    show K.mul (K.mul K.zero K.zero) K.zero = K.zero; lib_ring
  | n + 1 => by
    let A := sqR K n
    let L := lin K c n
    let C := cst K (c n) n
    show (A.mul (A.mul L L) L, A.add (A.mul (A.mul L L) C) (A.mul (A.add (A.mul L C) (A.mul C L)) L)) = (A.zero, A.zero)
    have h1 : A.mul (A.mul L L) L = A.zero := lin_cube F c n
    have h2 : A.add (A.mul (A.mul L L) C) (A.mul (A.add (A.mul L C) (A.mul C L)) L)
        = A.add (A.mul (A.mul L L) C) (A.add (A.mul (A.mul L L) C) (A.mul (A.mul L L) C)) := by lib_ring
    rw [h1, h2, three_sq K F.three' n]

/-- PS B = prod_{b in B} (lin b)^2. -/
def PS (N : Nat) : List (Nat → R) → Sq R N
  | [] => (sqR K N).one
  | b :: B => (sqR K N).mul ((sqR K N).mul (lin K b N) (lin K b N)) (PS N B)

/-- Sums of multiples of products of at least m linear forms from span(B). -/
inductive QG (N : Nat) (B : List (Nat → R)) : Nat → Sq R N → Prop
  | base (g : Sq R N) : QG N B 0 g
  | mulf (m : Nat) (x : Sq R N) (r : Nat → R) : QG N B m x → InSp K N B r → QG N B (m + 1) ((sqR K N).mul x (lin K r N))
  | add (m : Nat) (x y : Sq R N) : QG N B m x → QG N B m y → QG N B m ((sqR K N).add x y)
  | down (m : Nat) (x : Sq R N) : QG N B (m + 1) x → QG N B m x

theorem qg_gmul (N : Nat) (B : List (Nat → R)) (g : Sq R N) : ∀ m x, QG K N B m x → QG K N B m ((sqR K N).mul g x) := by
  intro m x h
  induction h with
  | base x => exact QG.base _
  | mulf m x r _ hr ih =>
    have e : (sqR K N).mul g ((sqR K N).mul x (lin K r N)) = (sqR K N).mul ((sqR K N).mul g x) (lin K r N) := by
      let A := sqR K N; show A.mul g (A.mul x (lin K r N)) = A.mul (A.mul g x) (lin K r N); lib_ring
    rw [e]; exact QG.mulf _ _ _ ih hr
  | add m x y _ _ i1 i2 =>
    have e : (sqR K N).mul g ((sqR K N).add x y) = (sqR K N).add ((sqR K N).mul g x) ((sqR K N).mul g y) := by
      let A := sqR K N; show A.mul g (A.add x y) = A.add (A.mul g x) (A.mul g y); lib_ring
    rw [e]; exact QG.add _ _ _ i1 i2
  | down m x _ ih => exact QG.down _ _ ih

theorem qg_pred (N : Nat) (B : List (Nat → R)) : ∀ m x, QG K N B m x → QG K N B (m - 1) x
  | 0, _, h => h
  | _ + 1, _, h => QG.down _ _ h

theorem qg_mulp (N : Nat) (B : List (Nat → R)) (r : Nat → R) (hr : InSp K N B r) :
    ∀ m x, QG K N B (m - 1) x → QG K N B m ((sqR K N).mul x (lin K r N))
  | 0, x, h => QG.down _ _ (QG.mulf 0 x r h hr)
  | m + 1, x, h => QG.mulf m x r h hr

theorem qg_zero (N : Nat) (B : List (Nat → R)) : ∀ m, QG K N B m (sqR K N).zero
  | 0 => QG.base _
  | m + 1 => by
    have h := QG.mulf m (sqR K N).zero (fun _ => K.zero) (qg_zero N B m) (InSp.zero)
    rw [lin_zero] at h
    have e : (sqR K N).mul (sqR K N).zero (sqR K N).zero = (sqR K N).zero := by
      let A := sqR K N; show A.mul A.zero A.zero = A.zero; lib_ring
    rw [e] at h; exact h

/-- A span element splits along the first generator. -/
theorem sp_split (N : Nat) (b : Nat → R) (B0 : List (Nat → R)) (r : Nat → R) (hr : InSp K N (b :: B0) r) :
    ∃ (a : R) (r' : Nat → R), InSp K N B0 r' ∧ lin K r N = (sqR K N).add ((sqR K N).mul (cst K a N) (lin K b N)) (lin K r' N) := by
  obtain ⟨c, hc⟩ := inSp_lcF K N (b :: B0) r hr
  refine ⟨c 0, lcF K B0 (fun i => c (i + 1)), LibAccVecSp.lcF_inSp K N B0 _, ?_⟩
  rw [lin_congr K N r _ hc]
  show lin K (fun j => K.add (K.mul (c 0) (b j)) (lcF K B0 (fun i => c (i + 1)) j)) N = _
  rw [lin_add, lin_smul]

/-- **Splitting by b-degree.** -/
theorem decomp (F : Fld K) (N : Nat) (b : Nat → R) (B0 : List (Nat → R)) :
    ∀ m x, QG K N (b :: B0) m x → ∃ x0 x1 x2, QG K N B0 m x0 ∧ QG K N B0 (m - 1) x1 ∧ QG K N B0 (m - 2) x2 ∧
      x = (sqR K N).add x0 ((sqR K N).add ((sqR K N).mul (lin K b N) x1)
        ((sqR K N).mul ((sqR K N).mul (lin K b N) (lin K b N)) x2)) := by
  intro m x h
  let A := sqR K N
  let bb := lin K b N
  induction h with
  | base g =>
    refine ⟨g, A.zero, A.zero, QG.base _, qg_zero K N B0 _, qg_zero K N B0 _, ?_⟩
    show g = A.add g (A.add (A.mul bb A.zero) (A.mul (A.mul bb bb) A.zero)); lib_ring
  | mulf m x r _ hr ih =>
    obtain ⟨x0, x1, x2, h0, h1, h2, hx⟩ := ih
    obtain ⟨a, r', hr', hl⟩ := sp_split K N b B0 r hr
    refine ⟨A.mul x0 (lin K r' N), A.add (A.mul (cst K a N) x0) (A.mul x1 (lin K r' N)),
      A.add (A.mul (cst K a N) x1) (A.mul x2 (lin K r' N)), QG.mulf m x0 r' h0 hr',
      QG.add _ _ _ (qg_gmul K N B0 (cst K a N) m x0 h0) (qg_mulp K N B0 r' hr' m x1 h1),
      QG.add _ _ _ (qg_gmul K N B0 _ _ _ h1) (qg_mulp K N B0 r' hr' (m + 1 - 2) x2 (by
          cases m with
          | zero => exact qg_pred K N B0 _ _ h2
          | succ k => exact h2)), ?_⟩
    rw [hx, hl]
    have hc := lin_cube K F b N
    have e : A.mul (A.add x0 (A.add (A.mul bb x1) (A.mul (A.mul bb bb) x2))) (A.add (A.mul (cst K a N) bb) (lin K r' N))
        = A.add (A.add (A.mul x0 (lin K r' N)) (A.add (A.mul bb (A.add (A.mul (cst K a N) x0) (A.mul x1 (lin K r' N))))
            (A.mul (A.mul bb bb) (A.add (A.mul (cst K a N) x1) (A.mul x2 (lin K r' N))))))
          (A.mul (A.mul (A.mul bb bb) bb) (A.mul (cst K a N) x2)) := by lib_ring
    show A.mul (A.add x0 (A.add (A.mul bb x1) (A.mul (A.mul bb bb) x2))) (A.add (A.mul (cst K a N) bb) (lin K r' N)) = _
    rw [e, hc]
    show A.add _ (A.mul A.zero (A.mul (cst K a N) x2)) = _
    have z : A.mul A.zero (A.mul (cst K a N) x2) = A.zero := by lib_ring
    rw [z]; lib_ring
  | add m x y _ _ i1 i2 =>
    obtain ⟨x0, x1, x2, h0, h1, h2, hx⟩ := i1
    obtain ⟨y0, y1, y2, g0, g1, g2, hy⟩ := i2
    refine ⟨A.add x0 y0, A.add x1 y1, A.add x2 y2, QG.add _ _ _ h0 g0, QG.add _ _ _ h1 g1, QG.add _ _ _ h2 g2, ?_⟩
    rw [hx, hy]
    show A.add (A.add x0 (A.add (A.mul bb x1) (A.mul (A.mul bb bb) x2))) (A.add y0 (A.add (A.mul bb y1) (A.mul (A.mul bb bb) y2)))
      = A.add (A.add x0 y0) (A.add (A.mul bb (A.add x1 y1)) (A.mul (A.mul bb bb) (A.add x2 y2)))
    lib_ring
  | down m x _ ih =>
    obtain ⟨x0, x1, x2, h0, h1, h2, hx⟩ := ih
    exact ⟨x0, x1, x2, QG.down _ _ h0, qg_pred K N B0 _ _ h1, qg_pred K N B0 _ _ h2, hx⟩

theorem sp_nil (N : Nat) (r : Nat → R) (h : InSp K N [] r) : ∀ j, j < N → r j = K.zero := by
  induction h with
  | zero => exact fun _ _ => rfl
  | gen v hv => exact nomatch hv
  | add v w _ _ i1 i2 => exact fun j hj => by show K.add (v j) (w j) = K.zero; rw [i1 j hj, i2 j hj]; lib_ring
  | smul c v _ i1 => exact fun j hj => by show K.mul c (v j) = K.zero; rw [i1 j hj]; lib_ring
  | congr v w _ he i1 => exact fun j hj => (he j hj).symm.trans (i1 j hj)

theorem qg_nil (N : Nat) : ∀ m x, QG K N [] (m + 1) x → x = (sqR K N).zero := by
  have key : ∀ m x, QG K N [] m x → 1 ≤ m → x = (sqR K N).zero := by
    intro m x h
    induction h with
    | base _ => exact fun h1 => absurd h1 (Nat.not_succ_le_zero 0)
    | mulf m x r _ hr _ =>
      intro _
      rw [lin_congr K N r (fun _ => K.zero) (sp_nil K N r hr), lin_zero]
      let A := sqR K N; show A.mul x A.zero = A.zero; lib_ring
    | add m x y _ _ i1 i2 => exact fun h1 => by rw [i1 h1, i2 h1]; let A := sqR K N; show A.add A.zero A.zero = A.zero; lib_ring
    | down m x _ ih => exact fun h1 => ih (Nat.le_succ_of_le h1)
  exact fun m x h => key (m + 1) x h (Nat.succ_le_succ (Nat.zero_le m))

theorem n1 (a : Nat) : ∀ j, a + 2 + 1 + j = a + 1 + (j + 2)
  | 0 => rfl
  | j + 1 => congrArg Nat.succ (n1 a j)

theorem n2 (a j : Nat) : a + 2 + 1 + j - 1 = a + 1 + (j + 1) := by rw [n1 a j]; rfl

theorem n3 (a j : Nat) : a + 2 + 1 + j - 2 = a + 1 + j := by rw [n1 a j]; rfl

/-- **Main.** More than 2|B| factors vanish; exactly 2|B| factors lie in the ideal of PS B. -/
theorem qg_main (F : Fld K) (N : Nat) : ∀ B : List (Nat → R),
    (∀ j x, QG K N B (2 * B.length + 1 + j) x → x = (sqR K N).zero) ∧
    (∀ x, QG K N B (2 * B.length) x → ∃ g, x = (sqR K N).mul g (PS K N B))
  | [] => ⟨fun j x h => qg_nil K N (0 + j) x (by
        have e : 2 * ([] : List (Nat → R)).length + 1 + j = 0 + j + 1 := by
          show 0 + 1 + j = 0 + j + 1; exact Nat.add_right_comm 0 1 j
        rw [e] at h; exact h),
      fun x _ => ⟨x, by show x = (sqR K N).mul x (sqR K N).one; let A := sqR K N; show x = A.mul x A.one; lib_ring⟩⟩
  | b :: B0 => by
    obtain ⟨hz, hi⟩ := qg_main F N B0
    let A := sqR K N
    let bb := lin K b N
    have ln : 2 * (b :: B0).length = 2 * B0.length + 2 := rfl
    refine ⟨fun j x h => ?_, fun x h => ?_⟩
    · rw [ln] at h
      obtain ⟨x0, x1, x2, h0, h1, h2, hx⟩ := decomp K F N b B0 _ x h
      have e0 : x0 = A.zero := hz (j + 2) x0 (by rw [← n1]; exact h0)
      have e1 : x1 = A.zero := hz (j + 1) x1 (by rw [← n2]; exact h1)
      have e2 : x2 = A.zero := hz j x2 (by rw [← n3]; exact h2)
      rw [hx, e0, e1, e2]
      show A.add A.zero (A.add (A.mul bb A.zero) (A.mul (A.mul bb bb) A.zero)) = A.zero; lib_ring
    · rw [ln] at h
      obtain ⟨x0, x1, x2, h0, h1, h2, hx⟩ := decomp K F N b B0 _ x h
      have e0 : x0 = A.zero := hz 1 x0 h0
      have e1 : x1 = A.zero := hz 0 x1 h1
      obtain ⟨g, hg⟩ := hi x2 h2
      refine ⟨g, ?_⟩
      rw [hx, e0, e1, hg]
      show A.add A.zero (A.add (A.mul bb A.zero) (A.mul (A.mul bb bb) (A.mul g (PS K N B0))))
        = A.mul g (A.mul (A.mul bb bb) (PS K N B0)); lib_ring

/-- Products of squares of forms from span(B). -/
theorem qg_ps (N : Nat) (B : List (Nat → R)) : ∀ W : List (Nat → R), (∀ w, w ∈ W → InSp K N B w) →
    QG K N B (2 * W.length) (PS K N W)
  | [], _ => QG.base _
  | w :: W, h => by
    have ih := qg_ps N B W (fun v hv => h v (List.Mem.tail w hv))
    have hw := h w (List.Mem.head W)
    have q := QG.mulf _ _ w (QG.mulf _ _ w ih hw) hw
    have e : (sqR K N).mul ((sqR K N).mul (PS K N W) (lin K w N)) (lin K w N) = PS K N (w :: W) := by
      let A := sqR K N
      show A.mul (A.mul (PS K N W) (lin K w N)) (lin K w N) = A.mul (A.mul (lin K w N) (lin K w N)) (PS K N W); lib_ring
    rw [e] at q; exact q

/-- **Change of basis for PS.** -/
theorem ps_change (F : Fld K) (N : Nat) (B W : List (Nat → R)) (hl : W.length = B.length) (h : ∀ w, w ∈ W → InSp K N B w) :
    ∃ g, PS K N W = (sqR K N).mul g (PS K N B) := by
  have q := qg_ps K N B W h
  rw [hl] at q
  exact (qg_main K F N B).2 _ q

/-- **PS B is killed by span(B).** -/
theorem ps_kill (F : Fld K) (N : Nat) (B : List (Nat → R)) (u : Nat → R) (hu : InSp K N B u) :
    (sqR K N).mul (PS K N B) (lin K u N) = (sqR K N).zero := by
  have q := QG.mulf _ _ u (qg_ps K N B B (fun w hw => InSp.gen w hw)) hu
  exact (qg_main K F N B).1 0 _ q

end LibAccQG

#print axioms LibAccQG.cst_add
#print axioms LibAccQG.lin_add
#print axioms LibAccQG.lin_zero
#print axioms LibAccQG.lin_cube
#print axioms LibAccQG.PS
#print axioms LibAccQG.QG
#print axioms LibAccQG.qg_gmul
#print axioms LibAccQG.qg_pred
#print axioms LibAccQG.qg_mulp
#print axioms LibAccQG.qg_zero
#print axioms LibAccQG.sp_split
#print axioms LibAccQG.decomp
#print axioms LibAccQG.sp_nil
#print axioms LibAccQG.qg_nil
#print axioms LibAccQG.n1
#print axioms LibAccQG.n2
#print axioms LibAccQG.n3
#print axioms LibAccQG.qg_main
#print axioms LibAccQG.qg_ps
#print axioms LibAccQG.ps_change
#print axioms LibAccQG.ps_kill
