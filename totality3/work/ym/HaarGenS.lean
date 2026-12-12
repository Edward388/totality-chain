/-
  ym/HaarGenS — T45C-g1 step 19 (polynomial model, part 3): the product Haar integral of a gauge group is positive on
  squares, ∫_{n links} p² ≥ 0 for every rational polynomial p.  Peel the first link: with p = Σ_t c_t x^{α_t} y^{β_t}
  (x the first link, y the others) the first-link integral of p² at the remaining links is the quadratic form of the
  Gram matrix M_{tt′} = h(x^{α_t} x^{α_{t′}}) in the coefficients A_t(y) = c_t y^{β_t}; M is positive semidefinite
  (HaarOK.pos), so M = Σ_k d_k l_k l_kᵀ with d_k ≥ 0 (ym/PsdSos.psd_sos over Q), and the first-link integral of p² is
  the sum of squares Σ_k d_k (Σ_t l_{kt} A_t)² in the remaining links, nonnegative by induction.
    q_dec          a rational is zero or not
    ev_term        a term at (σ :: c) is its first-link monomial at σ times its remaining coefficient at c
    h_gram         h(Σ_{t,t′} u_t u_{t′} b_t b_{t′}) = q_M(u)
    gram_psd       M is positive semidefinite
    partC_sq       the first-link integral of p² equals Σ_k d_k L_k² at every configuration
    integN_sq      ∫_{n links} p² ≥ 0
  Lean 4 core only, no axioms.
-/
import ym.HaarGenI
import ym.PsdSos
import stmt.clay.RatORing
import stmt.clay.MPIdent

namespace HaarGenS

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI
  Open.YangMillsC.RatORing

/-- a rational is zero or not -/
theorem q_dec (x : Q) : x = ratR.zero ∨ x ≠ ratR.zero := by
  cases hx : x.num with
  | ofNat k =>
    cases k with
    | zero => exact Or.inl (zero_eq x hx)
    | succ k =>
      refine Or.inr (fun e => ?_)
      have := num_eq_zero_of x e
      rw [hx] at this
      exact Nat.noConfusion (Int.ofNat.inj this)
  | negSucc k =>
    refine Or.inr (fun e => ?_)
    have := num_eq_zero_of x e
    rw [hx] at this
    exact Int.noConfusion this

theorem one_ne : ratR.one ≠ ratR.zero := fun e => Nat.noConfusion (Int.ofNat.inj (num_eq_zero_of _ e))

/-- sums of polynomials over j < n -/
def sumMP (f : Nat → MP) : Nat → MP
  | 0 => []
  | n + 1 => mpAdd (f 0) (sumMP (fun j => f (j + 1)) n)

theorem evP_sumMP (ρ : Nat → Q) : ∀ (n : Nat) (f : Nat → MP),
    evP ρ (sumMP f n) = PsdSos.sumN ratR (fun j => evP ρ (f j)) n
  | 0, _ => rfl
  | n + 1, f => by
    show evP ρ (mpAdd (f 0) (sumMP (fun j => f (j + 1)) n)) = _
    rw [evP_add, evP_sumMP ρ n]
    rfl

/-- the t-th term of a polynomial -/
def nthT : MP → Nat → Q × List Nat
  | [], _ => (zeroQ, [])
  | x :: _, 0 => x
  | _ :: p, t + 1 => nthT p t

theorem evP_terms (ρ : Nat → Q) : ∀ p : MP, evP ρ p = PsdSos.sumN ratR (fun t => evP ρ [nthT p t]) p.length
  | [] => rfl
  | (c, m) :: p => by
    show ratR.add (ratR.mul c (evMono ρ m)) (evP ρ p) =
      ratR.add (ratR.add (ratR.mul c (evMono ρ m)) ratR.zero) (PsdSos.sumN ratR (fun t => evP ρ [nthT p t]) p.length)
    rw [← evP_terms ρ p]
    generalize evP ρ p = A
    lib_ring

theorem prod_sums (f g : Nat → Q) (n n' : Nat) :
    ratR.mul (PsdSos.sumN ratR f n) (PsdSos.sumN ratR g n') =
      PsdSos.sumN ratR (fun t => PsdSos.sumN ratR (fun t' => ratR.mul (f t) (g t')) n') n := by
  rw [PsdSos.sumN_congr ratR n (fun t => PsdSos.sumN ratR (fun t' => ratR.mul (f t) (g t')) n')
      (fun t => ratR.mul (PsdSos.sumN ratR g n') (f t)) (fun t => by
        rw [PsdSos.sumN_mul]; exact ratR.mul_comm _ _),
    PsdSos.sumN_mul]
  exact ratR.mul_comm _ _

/-! ## OnlyX closure -/

theorem onlyX_app (N : Nat) (X Y : MP) (hX : OnlyX N X) (hY : OnlyX N Y) : OnlyX N (mpAdd X Y) := fun t ht v hv => by
  rcases MPIdent.mem_app_or ht with h | h
  · exact hX t h v hv
  · exact hY t h v hv

theorem onlyX_scaleM (N : Nat) (c : Q) (m : List Nat) (hm : ∀ v, v ∈ m → isX N v = true) :
    ∀ Y : MP, OnlyX N Y → OnlyX N (mpScale c m Y)
  | [] => fun _ _ ht => nomatch ht
  | (d, n) :: Y => fun hY t ht v hv => by
    cases ht with
    | head =>
      rcases MPIdent.mem_app_or hv with h | h
      · exact hm v h
      · exact hY (d, n) (List.Mem.head _) v h
    | tail _ h' => exact onlyX_scaleM N c m hm Y (fun t' ht' => hY t' (List.Mem.tail _ ht')) t h' v hv

theorem onlyX_mul (N : Nat) : ∀ X Y : MP, OnlyX N X → OnlyX N Y → OnlyX N (mpMul X Y)
  | [], _ => fun _ _ _ ht => nomatch ht
  | (c, m) :: X, Y => fun hX hY =>
    onlyX_app N _ _ (onlyX_scaleM N c m (fun v hv => hX (c, m) (List.Mem.head _) v hv) Y hY)
      (onlyX_mul N X Y (fun t ht => hX t (List.Mem.tail _ ht)) hY)

theorem onlyX_sumMP (N : Nat) : ∀ (n : Nat) (f : Nat → MP), (∀ j, OnlyX N (f j)) → OnlyX N (sumMP f n)
  | 0, _, _ => fun _ ht => nomatch ht
  | n + 1, f, hf => onlyX_app N _ _ (hf 0) (onlyX_sumMP N n _ (fun j => hf (j + 1)))

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the first-link monomial and the remaining coefficient of the t-th term -/
def bT (p : MP) (t : Nat) : MP := [(oneQ, fX G.N (nthT p t).2)]
def aT (p : MP) (t : Nat) : MP := shiftP (2 * G.N * G.N) [((nthT p t).1, fN G.N (nthT p t).2)]

theorem onlyX_bT (p : MP) (t : Nat) : OnlyX G.N (bT G p t) := onlyX_single G _ _ (fX_only G.N _)

theorem ev_term (x : Q × List Nat) (σ : Nat → Q) (c : List (Nat → Q)) :
    evC G.N [x] (σ :: c) = mulQ (evP σ [(oneQ, fX G.N x.2)]) (evC G.N (shiftP (2 * G.N * G.N) [(x.1, fN G.N x.2)]) c) := by
  cases x with
  | mk k m =>
    show evP (valOf (2 * G.N * G.N) (σ :: c)) [(k, m)] =
      mulQ (evP σ [(oneQ, fX G.N m)]) (evP (valOf (2 * G.N * G.N) c) (shiftP (2 * G.N * G.N) [(k, fN G.N m)]))
    rw [ev_shiftP, ← evP_ext (mix_val G σ c) [(k, m)]]
    show ratR.add (ratR.mul k (evMono (mix G.N σ (restV G c)) m)) ratR.zero =
      ratR.mul (ratR.add (ratR.mul ratR.one (evMono σ (fX G.N m))) ratR.zero)
        (ratR.add (ratR.mul k (evMono (restV G c) (fN G.N m))) ratR.zero)
    rw [ev_split G.N _ m, ev_fX, ev_fN]
    generalize evMono σ (fX G.N m) = x; generalize evMono (restV G c) (fN G.N m) = y
    show ratR.add (ratR.mul k (ratR.mul x y)) ratR.zero =
      ratR.mul (ratR.add (ratR.mul ratR.one x) ratR.zero) (ratR.add (ratR.mul k y) ratR.zero)
    lib_ring

theorem ev_psplit (p : MP) (σ : Nat → Q) (c : List (Nat → Q)) :
    evC G.N p (σ :: c) = PsdSos.sumN ratR (fun t => ratR.mul (evP σ (bT G p t)) (evC G.N (aT G p t) c)) p.length := by
  show evP _ p = _
  rw [evP_terms]
  exact PsdSos.sumN_congr ratR _ _ _ (fun t => ev_term G (nthT p t) σ c)

/-- the Gram matrix of the first-link monomials -/
def Mg (p : MP) (t t' : Nat) : Q := h (mpMul (bT G p t) (bT G p t'))

/-- the polynomial Σ_{t,t′} u_t u_{t′} b_t b_{t′} -/
def gramP (p : MP) (u : Nat → Q) : MP :=
  sumMP (fun t => sumMP (fun t' => mpScale (mulQ (u t) (u t')) [] (mpMul (bT G p t) (bT G p t'))) p.length) p.length

include hh in
theorem h_nil : h [] = zeroQ := by
  rw [show h [] = mulQ zeroQ (h []) from hh.smul zeroQ []]
  show ratR.mul ratR.zero (h []) = ratR.zero
  lib_ring

include hh in
theorem h_sumMP : ∀ (n : Nat) (f : Nat → MP), h (sumMP f n) = PsdSos.sumN ratR (fun j => h (f j)) n
  | 0, _ => h_nil G h hh
  | n + 1, f => by
    show h (mpAdd (f 0) (sumMP (fun j => f (j + 1)) n)) = _
    rw [hh.add, h_sumMP n]
    rfl

include hh in
theorem h_gram (p : MP) (u : Nat → Q) : h (gramP G p u) = PsdSos.qf ratR (Mg G h p) p.length u := by
  unfold gramP
  rw [h_sumMP G h hh]
  refine PsdSos.sumN_congr ratR _ _ _ (fun t => ?_)
  rw [h_sumMP G h hh, PsdSos.sumN_congr ratR _ _ (fun t' => ratR.mul (u t) (ratR.mul (u t') (Mg G h p t t')))
    (fun t' => by
      rw [hh.smul]
      show ratR.mul (ratR.mul (u t) (u t')) (Mg G h p t t') = _
      lib_ring), PsdSos.sumN_mul]

theorem evP_gramP (p : MP) (u : Nat → Q) (σ : Nat → Q) :
    evP σ (gramP G p u) = ratR.mul (PsdSos.sumN ratR (fun t => ratR.mul (u t) (evP σ (bT G p t))) p.length)
      (PsdSos.sumN ratR (fun t => ratR.mul (u t) (evP σ (bT G p t))) p.length) := by
  rw [prod_sums]
  unfold gramP
  rw [evP_sumMP]
  refine PsdSos.sumN_congr ratR _ _ _ (fun t => ?_)
  rw [evP_sumMP]
  refine PsdSos.sumN_congr ratR _ _ _ (fun t' => ?_)
  rw [evP_scale, evP_mul]
  show ratR.mul (ratR.mul (ratR.mul (u t) (u t')) ratR.one) (ratR.mul (evP σ (bT G p t)) (evP σ (bT G p t'))) = _
  generalize evP σ (bT G p t) = x; generalize evP σ (bT G p t') = y
  lib_ring

theorem onlyX_gramP (p : MP) (u : Nat → Q) : OnlyX G.N (gramP G p u) :=
  onlyX_sumMP G.N _ _ (fun t => onlyX_sumMP G.N _ _ (fun t' =>
    onlyX_scaleM G.N _ [] (fun _ hv => nomatch hv) _ (onlyX_mul G.N _ _ (onlyX_bT G p t) (onlyX_bT G p t'))))

include hh in
theorem Mg_symm (p : MP) (t t' : Nat) : Mg G h p t t' = Mg G h p t' t :=
  hh.congr _ _ (onlyX_mul G.N _ _ (onlyX_bT G p t) (onlyX_bT G p t')) (onlyX_mul G.N _ _ (onlyX_bT G p t') (onlyX_bT G p t))
    (fun ρ => by rw [evP_mul, evP_mul]; exact ratR.mul_comm _ _)

include hh in
/-- **the Gram matrix is positive semidefinite** -/
theorem gram_psd (p : MP) (u : Nat → Q) : ratO.le ratR.zero (PsdSos.qf ratR (Mg G h p) p.length u) := by
  rw [← h_gram G h hh]
  let q : MP := sumMP (fun t => mpScale (u t) [] (bT G p t)) p.length
  have hq : OnlyX G.N q := onlyX_sumMP G.N _ _ (fun t => onlyX_scaleM G.N _ [] (fun _ hv => nomatch hv) _ (onlyX_bT G p t))
  have hn : OnlyX G.N ([] : MP) := fun _ ht => nomatch ht
  have e : h (gramP G p u) = h (mpAdd (mpMul q q) (mpMul [] [])) :=
    hh.congr _ _ (onlyX_gramP G p u) (onlyX_app G.N _ _ (onlyX_mul G.N _ _ hq hq) (onlyX_mul G.N _ _ hn hn)) (fun σ => by
      rw [evP_gramP, evP_add, evP_mul, evP_mul, evP_sumMP]
      rw [PsdSos.sumN_congr ratR _ (fun j => evP σ (mpScale (u j) [] (bT G p j)))
        (fun t => ratR.mul (u t) (evP σ (bT G p t))) (fun t => by
          rw [evP_scale]; show ratR.mul (ratR.mul (u t) ratR.one) _ = _; lib_ring)]
      generalize PsdSos.sumN ratR (fun t => ratR.mul (u t) (evP σ (bT G p t))) p.length = S
      show ratR.mul S S = ratR.add (ratR.mul S S) (ratR.mul ratR.zero ratR.zero)
      lib_ring)
  rw [e]
  exact hh.pos q [] hq hn

/-- the remaining coefficient vector at c -/
def coefV (p : MP) (c : List (Nat → Q)) : Nat → Q := fun t => evC G.N (aT G p t) c

include hh in
theorem partC_sq_val (p : MP) (c : List (Nat → Q)) :
    evC G.N (partC G h (mpMul p p)) c = PsdSos.qf ratR (Mg G h p) p.length (coefV G p c) := by
  rw [ev_partC G h hh, ← h_gram G h hh]
  refine hh.congr _ _ (specH_only _ _ _) (onlyX_gramP G p _) (fun σ => ?_)
  rw [spec_ev, evC_mul, evP_gramP, ev_psplit]
  refine congrArg (fun z => ratR.mul z z) (PsdSos.sumN_congr ratR _ _ _ (fun t => ?_))
  exact ratR.mul_comm _ _

/-- the polynomial Σ_t l_t A_t in the remaining links -/
def linP (p : MP) (l : Nat → Q) : MP := sumMP (fun t => mpScale (l t) [] (aT G p t)) p.length

/-- Σ_{(d,l) ∈ D} d (Σ_t l_t A_t)² -/
def sosP (p : MP) : List (Q × (Nat → Q)) → MP
  | [] => []
  | e :: D => mpAdd (mpScale e.1 [] (mpMul (linP G p e.2) (linP G p e.2))) (sosP p D)

theorem ev_linP (p : MP) (l : Nat → Q) (c : List (Nat → Q)) :
    evC G.N (linP G p l) c = PsdSos.lin ratR l p.length (coefV G p c) := by
  show evP _ (sumMP _ _) = _
  rw [evP_sumMP]
  refine PsdSos.sumN_congr ratR _ _ _ (fun t => ?_)
  rw [evP_scale]
  show ratR.mul (ratR.mul (l t) ratR.one) (evC G.N (aT G p t) c) = ratR.mul (l t) (evC G.N (aT G p t) c)
  lib_ring

theorem ev_sosP (p : MP) (c : List (Nat → Q)) : ∀ D : List (Q × (Nat → Q)),
    evC G.N (sosP G p D) c = PsdSos.sosV ratR D p.length (coefV G p c)
  | [] => rfl
  | e :: D => by
    show evP _ (mpAdd _ _) = _
    rw [evP_add, evP_scale, evP_mul]
    show ratR.add (ratR.mul (ratR.mul e.1 ratR.one) (ratR.mul (evC G.N (linP G p e.2) c) (evC G.N (linP G p e.2) c)))
      (evC G.N (sosP G p D) c) = _
    rw [ev_linP, ev_sosP p c D]
    show _ = ratR.add (ratR.mul e.1 (ratR.mul (PsdSos.lin ratR e.2 p.length (coefV G p c))
      (PsdSos.lin ratR e.2 p.length (coefV G p c)))) (PsdSos.sosV ratR D p.length (coefV G p c))
    generalize PsdSos.lin ratR e.2 p.length (coefV G p c) = z
    generalize PsdSos.sosV ratR D p.length (coefV G p c) = w
    lib_ring

/-! ## linearity and positivity of the product integral -/

theorem integN_app (n : Nat) : ∀ X Y : MP, integN G h n (mpAdd X Y) = addQ (integN G h n X) (integN G h n Y)
  | [], Y => by show integN G h n Y = ratR.add ratR.zero _; lib_ring
  | (c, m) :: X, Y => by
    show addQ (mulQ c (integMonoN G h n m)) (integN G h n (mpAdd X Y)) = addQ (addQ (mulQ c (integMonoN G h n m)) (integN G h n X)) _
    rw [integN_app n X Y]
    show ratR.add _ (ratR.add _ _) = ratR.add (ratR.add _ _) _
    lib_ring

theorem integN_scale (n : Nat) (k : Q) : ∀ X : MP, integN G h n (mpScale k [] X) = mulQ k (integN G h n X)
  | [] => by show ratR.zero = ratR.mul k ratR.zero; lib_ring
  | (c, m) :: X => by
    show addQ (mulQ (mulQ k c) (integMonoN G h n ([] ++ m))) (integN G h n (mpScale k [] X)) =
      mulQ k (addQ (mulQ c (integMonoN G h n m)) (integN G h n X))
    rw [integN_scale n k X]
    show ratR.add (ratR.mul (ratR.mul k c) (integMonoN G h n m)) (ratR.mul k (integN G h n X)) =
      ratR.mul k (ratR.add (ratR.mul c (integMonoN G h n m)) (integN G h n X))
    generalize integMonoN G h n m = x; generalize integN G h n X = y
    lib_ring

theorem sq_nn (x : Q) : ratO.le ratR.zero (ratR.mul x x) := by
  rcases ratO.le_total ratR.zero x with h1 | h1
  · exact ratO.mul_nonneg _ _ h1 h1
  · have hn : ratO.le ratR.zero (ratR.neg x) := by
      have := ratO.add_le_add _ _ _ _ h1 (ratO.le_refl (ratR.neg x))
      rw [show ratR.add x (ratR.neg x) = ratR.zero from by lib_ring,
        show ratR.add ratR.zero (ratR.neg x) = ratR.neg x from by lib_ring] at this
      exact this
    have h2 := ratO.mul_nonneg _ _ hn hn
    rw [show ratR.mul (ratR.neg x) (ratR.neg x) = ratR.mul x x from by lib_ring] at h2
    exact h2

theorem nn_add {a b : Q} (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) := by
  have := ratO.add_le_add _ _ _ _ ha hb
  rw [show ratR.add ratR.zero ratR.zero = ratR.zero from by lib_ring] at this
  exact this

theorem integN_sosP (n : Nat) (p : MP) (ih : ∀ q : MP, ratO.le ratR.zero (integN G h n (mpMul q q))) :
    ∀ D : List (Q × (Nat → Q)), (∀ e, e ∈ D → ratO.le ratR.zero e.1) → ratO.le ratR.zero (integN G h n (sosP G p D))
  | [], _ => ratO.le_refl _
  | e :: D, hD => by
    show ratO.le ratR.zero (integN G h n (mpAdd _ _))
    rw [integN_app, integN_scale]
    exact nn_add (ratO.mul_nonneg _ _ (hD e (List.Mem.head _)) (ih _))
      (integN_sosP n p ih D (fun e' he' => hD e' (List.Mem.tail _ he')))

include hh in
/-- **the product Haar integral is positive on squares** -/
theorem integN_sq : ∀ (n : Nat) (p : MP), ratO.le ratR.zero (integN G h n (mpMul p p))
  | 0, p => by
    rw [integN_zeroC, evC_mul]
    exact sq_nn _
  | n + 1, p => by
    obtain ⟨D, hD, hDa⟩ := PsdSos.psd_sos ratR ratO invQ mul_invQ q_dec one_ne one_nn p.length (Mg G h p) (Mg_symm G h hh p) (gram_psd G h hh p)
    rw [integN_succ]
    have e := integN_ext G h hh n (partC G h (mpMul p p)) (sosP G p D) (fun c _ => by
      rw [partC_sq_val G h hh, ev_sosP, hDa])
    show ratO.le ratR.zero (integN G h n (partC G h (mpMul p p)))
    rw [e]
    exact integN_sosP G h n p (integN_sq n) D hD

end

end HaarGenS

#print axioms HaarGenS.q_dec
#print axioms HaarGenS.ev_term
#print axioms HaarGenS.h_gram
#print axioms HaarGenS.gram_psd
#print axioms HaarGenS.partC_sq_val
#print axioms HaarGenS.integN_sq
