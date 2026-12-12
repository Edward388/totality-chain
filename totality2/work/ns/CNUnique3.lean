/-
  ns/CNUnique3.lean — T37 goal s6g (CN step, uniqueness): two solutions a', a'' of the same projected Crank–Nicolson
  step of the 3D Fourier–Galerkin scheme on integer modes, from the same state a, coincide on the mode list once
  2·h²·G·|l| ≤ 1, where G is the Lipschitz constant of the projected force on the two midpoints (ForceLip.lip_mode);
  over an ordered field. (Existence on the small branch stays a hypothesis of CNSmallBranch; this is uniqueness.)
    mode_diff     |a' − a''|² ≤ h² |F' − F''|²   (per mode, from the two steps)
    lsum_const'   Σ_{r∈l} X = X·|l|
    force_diff    Σ_r |F'_r − F''_r|² ≤ (X·G)·|l|,  X = Σ|a' − a''|²
    lsum_zero_mem a nonnegative sum that vanishes vanishes termwise on l
    cn_unique3    the statement

  Lean 4 core plus ns/CNUnique, ns/ForceLip, ns/CNSmall. Proofs by hand.
-/
import ns.CNUnique
import ns.ForceLip
import ns.CNSmall

namespace CNUnique3
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce LerayProj PlanarCN
  StepStab3 ForceLip EnstGalerkin CNYoung CNSmall ForceSob

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem comp_sq (x y z f g h ν w : R)
    (s1 : K.add x (K.neg z) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add x z)))) f))
    (s2 : K.add y (K.neg z) = K.mul h (K.add (K.neg (K.mul ν (K.mul w (K.add y z)))) g)) :
    K.add (K.mul (K.add x (K.neg y)) (K.add x (K.neg y)))
        (K.mul (K.add (K.add (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))))
          (K.mul (K.add x (K.neg y)) (K.add x (K.neg y))))
      = K.mul (K.mul h h) (K.mul (K.add f (K.neg g)) (K.add f (K.neg g))) := by
  have hd := CNUnique.diff_step K z x y w f g h ν s1 s2
  revert hd
  generalize K.add x (K.neg y) = d
  generalize K.add f (K.neg g) = D
  intro hd
  have hz : K.add d (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w d))) D))) = K.zero := by
    calc K.add d (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w d))) D)))
        = K.add (K.mul h (K.add (K.neg (K.mul ν (K.mul w d))) D)) (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w d))) D))) := by
          rw [← hd]
      _ = K.zero := by lib_ring
  calc K.add (K.mul d d) (K.mul (K.add (K.add (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w)))
          (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w)))) (K.mul d d))
      = K.add (K.mul (K.mul h h) (K.mul D D))
          (K.mul (K.add d (K.neg (K.mul h (K.add (K.neg (K.mul ν (K.mul w d))) D))))
            (K.add (K.add d (K.mul (K.mul h (K.mul ν w)) d)) (K.mul h D))) := by lib_ring
    _ = K.mul (K.mul h h) (K.mul D D) := by rw [hz]; lib_ring

theorem mode_diff (h ν w : R) (hh : O.nn h) (hν : O.nn ν) (hw : O.nn w) (a a' a'' F' F'' : V3 R)
    (s1 : StepV K h ν w a' a F') (s2 : StepV K h ν w a'' a F'') :
    Le K O.toCone (dot3 K (sub3 K a' a'') (sub3 K a' a'')) (K.mul (K.mul h h) (dot3 K (sub3 K F' F'') (sub3 K F' F''))) := by
  have hq : O.nn (K.add (K.add (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w)))) :=
    O.nn_add _ _ (O.nn_add _ _ (O.nn_mul _ _ hh (O.nn_mul _ _ hν hw)) (O.nn_mul _ _ hh (O.nn_mul _ _ hν hw))) (O.nn_sq _)
  refine ⟨K.mul (K.add (K.add (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))))
    (dot3 K (sub3 K a' a'') (sub3 K a' a'')), O.nn_mul _ _ hq (d3nn K O.toCone _), ?_⟩
  have ex := comp_sq K a'.x a''.x a.x F'.x F''.x h ν w s1.1 s2.1
  have ey := comp_sq K a'.y a''.y a.y F'.y F''.y h ν w s1.2.1 s2.2.1
  have ez := comp_sq K a'.z a''.z a.z F'.z F''.z h ν w s1.2.2 s2.2.2
  show K.add (K.add (K.add (K.mul (K.add a'.x (K.neg a''.x)) (K.add a'.x (K.neg a''.x)))
      (K.mul (K.add a'.y (K.neg a''.y)) (K.add a'.y (K.neg a''.y)))) (K.mul (K.add a'.z (K.neg a''.z)) (K.add a'.z (K.neg a''.z))))
      (K.mul (K.add (K.add (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))))
        (K.add (K.add (K.mul (K.add a'.x (K.neg a''.x)) (K.add a'.x (K.neg a''.x)))
          (K.mul (K.add a'.y (K.neg a''.y)) (K.add a'.y (K.neg a''.y)))) (K.mul (K.add a'.z (K.neg a''.z)) (K.add a'.z (K.neg a''.z)))))
    = K.mul (K.mul h h) (K.add (K.add (K.mul (K.add F'.x (K.neg F''.x)) (K.add F'.x (K.neg F''.x)))
      (K.mul (K.add F'.y (K.neg F''.y)) (K.add F'.y (K.neg F''.y)))) (K.mul (K.add F'.z (K.neg F''.z)) (K.add F'.z (K.neg F''.z))))
  revert ex ey ez
  generalize K.add a'.x (K.neg a''.x) = dx
  generalize K.add a'.y (K.neg a''.y) = dy
  generalize K.add a'.z (K.neg a''.z) = dz
  generalize K.add F'.x (K.neg F''.x) = fx
  generalize K.add F'.y (K.neg F''.y) = fy
  generalize K.add F'.z (K.neg F''.z) = fz
  generalize K.add (K.add (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) (K.mul (K.mul h (K.mul ν w)) (K.mul h (K.mul ν w))) = q
  intro ex ey ez
  calc K.add (K.add (K.add (K.mul dx dx) (K.mul dy dy)) (K.mul dz dz)) (K.mul q (K.add (K.add (K.mul dx dx) (K.mul dy dy)) (K.mul dz dz)))
      = K.add (K.add (K.add (K.mul dx dx) (K.mul q (K.mul dx dx))) (K.add (K.mul dy dy) (K.mul q (K.mul dy dy))))
          (K.add (K.mul dz dz) (K.mul q (K.mul dz dz))) := by lib_ring
    _ = K.add (K.add (K.mul (K.mul h h) (K.mul fx fx)) (K.mul (K.mul h h) (K.mul fy fy))) (K.mul (K.mul h h) (K.mul fz fz)) := by
        rw [ex, ey, ez]
    _ = _ := by lib_ring

theorem lsum_const' (X : R) : ∀ l : List I, lsum K (fun _ => X) l = K.mul X (lsum K (fun _ => K.one) l)
  | [] => by
    show K.zero = K.mul X K.zero
    lib_ring
  | _ :: l => by
    show K.add X (lsum K (fun _ => X) l) = K.mul X (K.add K.one (lsum K (fun _ => K.one) l))
    rw [lsum_const' X l]
    generalize lsum K (fun _ => K.one) l = n
    lib_ring

theorem le_const (f : I → R) (c : R) (h : ∀ r, Le K O.toCone (f r) c) (l : List I) :
    Le K O.toCone (lsum K f l) (K.mul c (lsum K (fun _ => K.one) l)) := by
  have t := lsum_le2 K O.toCone f (fun _ => c) h l
  rw [lsum_const' K c l] at t
  exact t

theorem lip_alg (ι X Sk S1 Sb n : R) :
    K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul ι ι) (K.mul X Sk)) S1))
      (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul ι ι) (K.mul Sb Sk)) (K.mul X n)))
    = K.mul X (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul Sk S1)))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (K.mul Sb Sk) n)))) := by lib_ring

theorem lsum_zero_mem (f : I → R) (hf : ∀ i, O.nn (f i)) : ∀ l : List I, lsum K f l = K.zero → ∀ r, r ∈ l → f r = K.zero
  | [], _, _, hr => nomatch hr
  | x :: l, h, r, hr => by
    have hs : O.nn (lsum K f l) := lnn K O.toCone f hf l
    have h1 : f x = K.zero := nn_sum_zero K O (f x) (lsum K f l) (hf x) hs h
    have h2 : lsum K f l = K.zero := by
      apply nn_sum_zero K O (lsum K f l) (f x) hs (hf x)
      have e : K.add (lsum K f l) (f x) = K.add (f x) (lsum K f l) := K.add_comm _ _
      rw [e]
      exact h
    cases hr with
    | head => exact h1
    | tail _ hm => exact lsum_zero_mem f hf l h2 r hm

include O in
theorem d3_zero (v : V3 R) (h : dot3 K v v = K.zero) : v.x = K.zero ∧ v.y = K.zero ∧ v.z = K.zero := by
  have h' : K.add (K.add (K.mul v.x v.x) (K.mul v.y v.y)) (K.mul v.z v.z) = K.zero := h
  have hxy : K.add (K.mul v.x v.x) (K.mul v.y v.y) = K.zero :=
    nn_sum_zero K O _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _) h'
  have hz : K.mul v.z v.z = K.zero := by
    apply nn_sum_zero K O _ _ (O.nn_sq _) (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _))
    rw [K.add_comm]
    exact h'
  have hx : K.mul v.x v.x = K.zero := nn_sum_zero K O _ _ (O.nn_sq _) (O.nn_sq _) hxy
  have hy : K.mul v.y v.y = K.zero := by
    apply nn_sum_zero K O _ _ (O.nn_sq _) (O.nn_sq _)
    rw [K.add_comm]
    exact hxy
  exact ⟨CNUnique.sq_zero' K O _ hx, CNUnique.sq_zero' K O _ hy, CNUnique.sq_zero' K O _ hz⟩

theorem sub_zero_eq (x y : R) (h : K.add x (K.neg y) = K.zero) : x = y :=
  calc x = K.add (K.add x (K.neg y)) y := by lib_ring
    _ = y := by rw [h]; lib_ring

theorem zero_of_le (X G n hh2 : R) (hX : O.nn X) (s3 : Le K O.toCone X (K.mul hh2 (K.mul (K.mul X G) n)))
    (hs : Le K O.toCone (K.add (K.mul hh2 (K.mul G n)) (K.mul hh2 (K.mul G n))) K.one) : X = K.zero := by
  have e : K.mul hh2 (K.mul (K.mul X G) n) = K.mul (K.mul hh2 (K.mul G n)) X := by lib_ring
  rw [e] at s3
  have t1 := le_add' K O.toCone _ _ _ _ s3 s3
  have t2 := le_mul_right' K O.toCone hs hX
  have e2 : K.add (K.mul (K.mul hh2 (K.mul G n)) X) (K.mul (K.mul hh2 (K.mul G n)) X)
      = K.mul (K.add (K.mul hh2 (K.mul G n)) (K.mul hh2 (K.mul G n))) X := by
    generalize K.mul hh2 (K.mul G n) = m
    lib_ring
  rw [e2] at t1
  have t3 := le_trans' K O.toCone _ _ _ t1 t2
  have e3 : K.mul K.one X = K.add K.zero X := by lib_ring
  rw [e3] at t3
  have t4 := cancel_le K O.toCone X K.zero X t3
  exact O.antisym _ _ t4 ⟨X, hX, K.zero_add X⟩

/-- **Uniqueness of the 3D CN step** for 2h²·G·|l| ≤ 1. -/
theorem cn_unique3 (l : List I) (kz : I → TriadSparse.Mode) (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (κ : I → R)
    (a a' a'' : I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st1 : ∀ r, StepV K h ν (wt K kz r) (a' r) (a r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r)))
    (st2 : ∀ r, StepV K h ν (wt K kz r) (a'' r) (a r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a'' p) (a p)) (fun p => add3 K (a'' p) (a p)) r)))
    (hsmall : Le K O.toCone
      (K.add (K.mul (K.mul h h) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
          (K.mul (lsum K (fun q => dot3 K (kv K kz q) (kv K kz q)) l)
            (lsum K (fun _ => lsum K (fun q => dot3 K (add3 K (a' q) (a q)) (add3 K (a' q) (a q))) l) l))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (K.mul (lsum K (fun p => dot3 K (add3 K (a'' p) (a p)) (add3 K (a'' p) (a p))) l)
            (lsum K (fun q => dot3 K (kv K kz q) (kv K kz q)) l)) (lsum K (fun _ => K.one) l)))))
          (lsum K (fun _ => K.one) l)))
        (K.mul (K.mul h h) (K.mul (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
          (K.mul (lsum K (fun q => dot3 K (kv K kz q) (kv K kz q)) l)
            (lsum K (fun _ => lsum K (fun q => dot3 K (add3 K (a' q) (a q)) (add3 K (a' q) (a q))) l) l))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (K.mul (lsum K (fun p => dot3 K (add3 K (a'' p) (a p)) (add3 K (a'' p) (a p))) l)
            (lsum K (fun q => dot3 K (kv K kz q) (kv K kz q)) l)) (lsum K (fun _ => K.one) l)))))
          (lsum K (fun _ => K.one) l))))
      K.one) :
    ∀ r, r ∈ l → a' r = a'' r := by
  have hn : O.nn (lsum K (fun (_ : I) => K.one) l) := lnn K O.toCone _ (fun _ => RatModel.nn_one' K O.toCone) l
  -- the per-mode force difference
  have fd : ∀ r, Le K O.toCone
      (dot3 K (sub3 K (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r))
          (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a'' p) (a p)) (fun p => add3 K (a'' p) (a p)) r)))
        (sub3 K (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r))
          (proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a'' p) (a p)) (fun p => add3 K (a'' p) (a p)) r))))
      (K.mul (lsum K (fun p => dot3 K (sub3 K (add3 K (a' p) (a p)) (add3 K (a'' p) (a p))) (sub3 K (add3 K (a' p) (a p)) (add3 K (a'' p) (a p)))) l)
        (K.add (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
          (K.mul (lsum K (fun q => dot3 K (kv K kz q) (kv K kz q)) l)
            (lsum K (fun _ => lsum K (fun q => dot3 K (add3 K (a' q) (a q)) (add3 K (a' q) (a q))) l) l))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (K.mul (lsum K (fun p => dot3 K (add3 K (a'' p) (a p)) (add3 K (a'' p) (a p))) l)
            (lsum K (fun q => dot3 K (kv K kz q) (kv K kz q)) l)) (lsum K (fun _ => K.one) l)))))) := by
    intro r
    have lm := lip_mode K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p))
      (fun p => add3 K (a'' p) (a p)) (κ r) r (fun p q r => ForceUniform.delta01 K kz p q r) (hκn r) (hκ r)
    rw [lsum_const' K (lsum K (fun q => dot3 K (sub3 K (add3 K (a' q) (a q)) (add3 K (a'' q) (a q)))
      (sub3 K (add3 K (a' q) (a q)) (add3 K (a'' q) (a q)))) l) l, lip_alg] at lm
    exact lm
  -- X = Σ|a' − a''|² equals the midpoint difference sum
  have hX : lsum K (fun p => dot3 K (sub3 K (add3 K (a' p) (a p)) (add3 K (a'' p) (a p))) (sub3 K (add3 K (a' p) (a p)) (add3 K (a'' p) (a p)))) l
      = lsum K (fun p => dot3 K (sub3 K (a' p) (a'' p)) (sub3 K (a' p) (a'' p))) l := by
    apply lsum_ext
    intro p
    have e : sub3 K (add3 K (a' p) (a p)) (add3 K (a'' p) (a p)) = sub3 K (a' p) (a'' p) := by
      apply ForceBilin.v3_ext
      · show K.add (K.add (a' p).x (a p).x) (K.neg (K.add (a'' p).x (a p).x)) = K.add (a' p).x (K.neg (a'' p).x)
        generalize (a' p).x = u; generalize (a'' p).x = v; generalize (a p).x = z; lib_ring
      · show K.add (K.add (a' p).y (a p).y) (K.neg (K.add (a'' p).y (a p).y)) = K.add (a' p).y (K.neg (a'' p).y)
        generalize (a' p).y = u; generalize (a'' p).y = v; generalize (a p).y = z; lib_ring
      · show K.add (K.add (a' p).z (a p).z) (K.neg (K.add (a'' p).z (a p).z)) = K.add (a' p).z (K.neg (a'' p).z)
        generalize (a' p).z = u; generalize (a'' p).z = v; generalize (a p).z = z; lib_ring
    rw [e]
  rw [hX] at fd
  -- X ≤ h² Σ_r |ΔF_r|² ≤ h² (X G) |l|
  have s1 := lsum_le2 K O.toCone _ _ (fun r => mode_diff K O h ν (wt K kz r) hh hν (d3nn K O.toCone (kv K kz r))
    (a r) (a' r) (a'' r) _ _ (st1 r) (st2 r)) l
  rw [lsum_mul_left] at s1
  have s2 := le_const K O _ _ fd l
  have s3 := le_trans' K O.toCone _ _ _ s1 (le_mul_nn K O.toCone (K.mul h h) _ _ (O.nn_sq h) s2)
  have X0 := zero_of_le K O _ _ _ _ (lnn K O.toCone _ (fun p => d3nn K O.toCone (sub3 K (a' p) (a'' p))) l) s3 hsmall
  intro r hr
  have z := d3_zero K O _ (lsum_zero_mem K O _ (fun p => d3nn K O.toCone (sub3 K (a' p) (a'' p))) l X0 r hr)
  exact ForceBilin.v3_ext _ _ (sub_zero_eq K _ _ z.1) (sub_zero_eq K _ _ z.2.1) (sub_zero_eq K _ _ z.2.2)

end Ord
end CNUnique3

#print axioms CNUnique3.comp_sq
#print axioms CNUnique3.mode_diff
#print axioms CNUnique3.lsum_const'
#print axioms CNUnique3.le_const
#print axioms CNUnique3.lip_alg
#print axioms CNUnique3.lsum_zero_mem
#print axioms CNUnique3.d3_zero
#print axioms CNUnique3.sub_zero_eq
#print axioms CNUnique3.zero_of_le
#print axioms CNUnique3.cn_unique3
