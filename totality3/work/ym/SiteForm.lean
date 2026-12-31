/-
  ym/SiteForm — T45, CL1-b3 (Band0, region of BandP, step 47m-15ao): the identities of ym/OpHodge in numbered sites and links.
  The sites are numbered by κ, κ' (N of them) and the link in the direction i at the site y has the number ν i y < M.
    lp_m, dv_m   the Laplacian and the divergence are the matrices Lp and Dm
    lp_s, lp_nn  Lp is symmetric and ≥ 0
    form         for N = r + a, M = a + b, φ = 0 at the first r sites and B = 0 on the first a links, the form
                 **Σ_{i,j} |d_i A_j|² + μ Σ |A_i|² at A = B + dφ is the form Tt of ym/RootLow**
  The maps U_i are HYPOTHESES (commuting, keeping the length), so are the numberings; the box and its tree are not treated here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OpHodge
import ym.TreeNum

namespace SiteForm

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys OpHodge
open PivFun (su)
open ModeSum (su_ext su_add su_mul su_nn)
open BoxPiv (su_spl)
open GaugePiv (Lm)
open RootLow (cj Tt kb ip ww rq)
open RootTop (cz)
open NumSys (bas bas_s kr t_su Nm')

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x) (n : Nat)

include o in
theorem dv_e (A B : Nat → X → Q) (h : ∀ i, i < n → ∀ x, A i x = B i x) (x : X) : dv R n A x = dv R n B x := by
  unfold dv db
  exact su_ext n _ _ (fun i hi => by rw [(o i).lR.ex _ _ (h i hi) x, h i hi x])

include o in
theorem dv_l (c : Q) (A B : Nat → X → Q) (x : X) : dv R n (fun i x => ratR.add (ratR.mul c (A i x)) (B i x)) x = ratR.add (ratR.mul c (dv R n A x)) (dv R n B x) := by
  unfold dv db
  rw [← su_mul, ← su_add]
  refine su_ext n _ _ (fun i _ => ?_)
  show ratR.add (R i (fun x => ratR.add (ratR.mul c (A i x)) (B i x)) x) (ratR.neg (ratR.add (ratR.mul c (A i x)) (B i x))) =
    ratR.add (ratR.mul c (ratR.add (R i (A i) x) (ratR.neg (A i x)))) (ratR.add (R i (B i) x) (ratR.neg (B i x)))
  rw [(o i).lR.ln]
  lib_ring

include o in
theorem lp_ln : Ln (lp U R n) := ⟨fun f g h x => dv_e U R o n (fun i => df U i f) (fun i => df U i g) (fun i _ y => by
    unfold df
    rw [(o i).lT.ex _ _ h y, h y]) x, fun c f g x => by
  refine Eq.trans ?_ (dv_l U R o n c (fun i => df U i f) (fun i => df U i g) x)
  refine dv_e U R o n _ _ (fun i _ y => ?_) x
  show ratR.add (U i (fun x => ratR.add (ratR.mul c (f x)) (g x)) y) (ratR.neg (ratR.add (ratR.mul c (f y)) (g y))) =
    ratR.add (ratR.mul c (ratR.add (U i f y) (ratR.neg (f y)))) (ratR.add (U i g y) (ratR.neg (g y)))
  rw [(o i).lT.ln]
  lib_ring⟩

include hs o in
theorem lp_p (f g : X → Q) : s (fun x => ratR.mul (lp U R n f x) (g x)) = su n (fun i => s (fun x => ratR.mul (df U i f x) (df U i g x))) := by
  have e : ∀ x, ratR.mul (lp U R n f x) (g x) = su n (fun i => ratR.mul (db R i (df U i f) x) (g x)) := fun x => by
    unfold lp
    rw [ratR.mul_comm, ← su_mul]
    exact su_ext n _ _ (fun i _ => ratR.mul_comm _ _)
  rw [hs.ex _ _ e, s_su hs (fun i x => ratR.mul (db R i (df U i f) x) (g x)) n]
  exact su_ext n _ _ (fun i _ => adj' hs U R o i (df U i f) g)

variable (N : Nat) (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s N κ κ')

/-- the matrix of the Laplacian -/
def Lp (i j : Nat) : Q := lp U R n (fun x => bas j (κ' x)) (κ i)

include o hN in
theorem lp_m (g : Nat → Q) (i : Nat) : lp U R n (fun x => g (κ' x)) (κ i) = Lm N (Lp U R n κ κ') g i := by
  rw [(lp_ln U R o n).ex _ (fun x => su N (fun j => ratR.mul (g j) (bas j (κ' x)))) (fun x => (kr (κ' x) g N (hN.1 x)).symm) (κ i), t_su (lp_ln U R o n) (κ i) g (fun j x => bas j (κ' x)) N]
  exact su_ext N _ _ (fun j _ => ratR.mul_comm _ _)

include hN in
/-- a sum over the sites -/
theorem s_n (f : X → Q) (g : Nat → Q) (h : ∀ i, i < N → f (κ i) = g i) : s f = su N g := (hN.2.2.2 f).trans (su_ext N _ _ h)

include hs o hN in
theorem lp_e (f g : Nat → Q) : su N (fun i => ratR.mul (Lm N (Lp U R n κ κ') f i) (g i)) = su n (fun i => s (fun x => ratR.mul (df U i (fun x => f (κ' x)) x) (df U i (fun x => g (κ' x)) x))) := by
  rw [← lp_p hs U R o n]
  refine (s_n N κ κ' hN _ _ (fun i hi => ?_)).symm
  rw [lp_m U R o n N κ κ' hN f i, hN.2.2.1 i hi]

include hs o hN in
theorem lp_s (i j : Nat) (hi : i < N) (hj : j < N) : Lp U R n κ κ' i j = Lp U R n κ κ' j i := by
  have e : ∀ i j, i < N → j < N → Lp U R n κ κ' i j = su N (fun k => ratR.mul (Lm N (Lp U R n κ κ') (bas j) k) (bas i k)) := fun i j hi hj => by
    rw [su_ext N _ (fun k => ratR.mul (Lm N (Lp U R n κ κ') (bas j) k) (bas k i)) (fun k _ => by rw [bas_s i k]), kr i _ N hi]
    unfold Lm
    rw [su_ext N _ (fun k => ratR.mul (Lp U R n κ κ' i k) (bas k j)) (fun k _ => by rw [bas_s j k]), kr j _ N hj]
  rw [e i j hi hj, e j i hj hi, lp_e hs U R o n N κ κ' hN, lp_e hs U R o n N κ κ' hN]
  exact su_ext n _ _ (fun k _ => hs.ex _ _ (fun x => ratR.mul_comm _ _))

include hN in
theorem nm_nn (f : X → Q) : ratO.le ratR.zero (nm (s := s) f) := by
  unfold nm
  rw [hN.2.2.2]
  exact su_nn N _ (fun _ _ => TwistGap.sq0 ratR ratO _)

include hs o hN in
theorem lp_nn (f : Nat → Q) : ratO.le ratR.zero (su N (fun i => ratR.mul (Lm N (Lp U R n κ κ') f i) (f i))) := by
  rw [lp_e hs U R o n N κ κ' hN]
  exact su_nn n _ (fun i _ => nm_nn N κ κ' hN (df U i (fun x => f (κ' x))))

variable (M : Nat) (ν : Nat → Nat → Nat) (hν : ∀ i y, i < n → y < N → ν i y < M)

/-- the field of the numbers on the links -/
def fl (A : Nat → Q) (i : Nat) (x : X) : Q := A (ν i (κ' x))

/-- the matrix of the divergence -/
def Dm (k j : Nat) : Q := dv R n (fl κ' ν (bas j)) (κ k)

include o hN hν in
theorem dv_m (A : Nat → Q) (k : Nat) : dv R n (fl κ' ν A) (κ k) = su M (fun j => ratR.mul (Dm R n κ κ' ν k j) (A j)) := by
  have l : Ln (fun (A : Nat → Q) (x : X) => dv R n (fl κ' ν A) x) := ⟨fun f g h x => dv_e U R o n _ _ (fun i _ y => h _) x, fun c f g x => dv_l U R o n c (fl κ' ν f) (fl κ' ν g) x⟩
  have a := t_su l (κ k) A bas M
  refine Eq.trans (dv_e U R o n _ (fl κ' ν (fun y => su M (fun j => ratR.mul (A j) (bas j y)))) (fun i hi x => (kr (ν i (κ' x)) A M (hν i _ hi (hN.1 x))).symm) (κ k)) (a.trans ?_)
  exact su_ext M _ _ (fun j _ => ratR.mul_comm _ _)

/-- the copies of the scalar form -/
def Fc (μ : Q) (A : Nat → X → Q) : Q := ratR.add (su n (fun i => su n (fun j => nm (s := s) (df U i (A j))))) (ratR.mul μ (su n (fun i => nm (s := s) (A i))))

/-- the curl -/
def cB (A : Nat → X → Q) : Q := ratR.mul HalfOb.hf (su n (fun i => su n (fun j => nm (s := s) (cu U A i j))))

include hs o cm in
/-- the form at B + dφ -/
theorem fc_g (μ : Q) (B : Nat → X → Q) (φ : X → Q) : Fc (s := s) U n μ (gg U B φ) = ratR.add (ratR.add (cB (s := s) U n B) (nm (s := s) (fun x => ratR.add (dv R n B x) (lp U R n φ x))))
    (ratR.mul μ (ratR.add (su n (fun i => nm (s := s) (B i))) (ratR.add (ratR.mul OpHodge.t2 (s (fun x => ratR.mul (dv R n B x) (φ x)))) (s (fun x => ratR.mul (lp U R n φ x) (φ x)))))) := by
  have h := hodge hs U R o cm n (gg U B φ)
  have c : su n (fun i => su n (fun j => nm (s := s) (cu U (gg U B φ) i j))) = su n (fun i => su n (fun j => nm (s := s) (cu U B i j))) :=
    su_ext n _ _ (fun i _ => su_ext n _ _ (fun j _ => hs.ex _ _ (fun x => by rw [cu_g U R o cm B φ i j x])))
  have d : nm (s := s) (dv R n (gg U B φ)) = nm (s := s) (fun x => ratR.add (dv R n B x) (lp U R n φ x)) := hs.ex _ _ (fun x => by rw [dv_g U R o n B φ x])
  rw [c, d] at h
  unfold Fc cB
  rw [mass hs U R o n B φ]
  generalize su n (fun i => su n (fun j => nm (s := s) (df U i (gg U B φ j)))) = x at h ⊢
  generalize su n (fun i => su n (fun j => nm (s := s) (cu U B i j))) = y at h ⊢
  generalize nm (s := s) (fun x => ratR.add (dv R n B x) (lp U R n φ x)) = z at h ⊢
  have e : x = ratR.add (ratR.mul HalfOb.hf y) z := by
    have u : ∀ w, ratR.mul HalfOb.hf (ratR.mul OpHodge.t2 w) = w := fun w => by
      have q : ratR.mul HalfOb.hf (ratR.mul OpHodge.t2 w) = ratR.mul (ratR.add HalfOb.hf HalfOb.hf) w := by
        unfold OpHodge.t2
        lib_ring
      rw [q, HalfOb.hf_e]
      exact ratR.one_mul w
    have v := congrArg (ratR.mul HalfOb.hf) h
    rw [u] at v
    rw [← v, ← u z, u z]
    have q : ratR.mul HalfOb.hf (ratR.add y (ratR.mul OpHodge.t2 z)) = ratR.add (ratR.mul HalfOb.hf y) (ratR.mul HalfOb.hf (ratR.mul OpHodge.t2 z)) := by lib_ring
    rw [q, u]
  rw [e]
end

section
variable {X : Type} {s : (X → Q) → Q} (hs : Sm s) (U R : Nat → (X → Q) → X → Q) (o : ∀ i, Ob s s (U i) (R i) ratR.one) (cm : ∀ i j f x, U i (U j f) x = U j (U i f) x) (n r a b : Nat)
  (κ : Nat → X) (κ' : X → Nat) (hN : Nm' s (r + a) κ κ') (ν : Nat → Nat → Nat) (hν : ∀ i y, i < n → y < r + a → ν i y < a + b)

/-- the field of the numbers off the tree -/
def Bf (B : Nat → Q) : Nat → X → Q := fl κ' ν (cj a (fun _ => ratR.zero) B)

/-- the function which is 0 at the root -/
def Pf (φ : Nat → Q) (x : X) : Q := cj r (fun _ => ratR.zero) φ (κ' x)

include hs o cm hN hν in
/-- **the form in numbers** -/
theorem form (μ : Q) (φ B : Nat → Q) : Fc (s := s) U n μ (gg U (Bf a κ' ν B) (Pf r κ' φ)) =
    Tt a b r (fun i j => Lp U R n κ κ' (r + i) (r + j)) (fun i j => Dm R n κ κ' ν (r + i) (a + j)) (fun q i => Lp U R n κ κ' q (r + i)) (fun q j => Dm R n κ κ' ν q (a + j))
      (fun B => cB (s := s) U n (Bf a κ' ν B)) (fun B => su n (fun i => nm (s := s) (Bf a κ' ν B i))) μ φ B := by
  have eD : ∀ k, dv R n (Bf a κ' ν B) (κ k) = su b (fun j => ratR.mul (Dm R n κ κ' ν k (a + j)) (B j)) := fun k => (dv_m U R o n (r + a) κ κ' hN (a + b) ν hν (cj a (fun _ => ratR.zero) B) k).trans (cz a b (Dm R n κ κ' ν k) B)
  have eL : ∀ k, lp U R n (Pf r κ' φ) (κ k) = su a (fun j => ratR.mul (Lp U R n κ κ' k (r + j)) (φ j)) := fun k => (lp_m U R o n (r + a) κ κ' hN (cj r (fun _ => ratR.zero) φ) k).trans (cz r a (Lp U R n κ κ' k) φ)
  have eP : ∀ k, k < r + a → Pf r κ' φ (κ k) = cj r (fun _ => ratR.zero) φ k := fun k hk => congrArg (cj r (fun _ => ratR.zero) φ) (hN.2.2.1 k hk)
  have e1 : nm (s := s) (fun x => ratR.add (dv R n (Bf a κ' ν B) x) (lp U R n (Pf r κ' φ) x)) = ratR.add
      (su a (fun i => ratR.mul (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j)))) (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j))))))
      (su r (fun i => ratR.mul (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j)))) (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j)))))) := by
    unfold nm
    rw [s_n (r + a) κ κ' hN _ (fun i => ratR.mul (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j)))) (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))))) (fun i _ => by
      show ratR.mul (ratR.add (dv R n (Bf a κ' ν B) (κ i)) (lp U R n (Pf r κ' φ) (κ i))) (ratR.add (dv R n (Bf a κ' ν B) (κ i)) (lp U R n (Pf r κ' φ) (κ i))) = _
      rw [eD i, eL i]), su_spl]
  have e2 : s (fun x => ratR.mul (dv R n (Bf a κ' ν B) x) (Pf r κ' φ x)) = su a (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (φ i)) :=
    (s_n (r + a) κ κ' hN _ (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (cj r (fun _ => ratR.zero) φ i)) (fun i hi => by
      show ratR.mul (dv R n (Bf a κ' ν B) (κ i)) (Pf r κ' φ (κ i)) = _
      rw [eD i, eP i hi])).trans (cz r a (fun i => su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) φ)
  have e3 : s (fun x => ratR.mul (lp U R n (Pf r κ' φ) x) (Pf r κ' φ x)) = su a (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j))) (φ i)) :=
    (s_n (r + a) κ κ' hN _ (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))) (cj r (fun _ => ratR.zero) φ i)) (fun i hi => by
      show ratR.mul (lp U R n (Pf r κ' φ) (κ i)) (Pf r κ' φ (κ i)) = _
      rw [eL i, eP i hi])).trans (cz r a (fun i => su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))) φ)
  rw [fc_g hs U R o cm n μ, e1, e2, e3]
  have q1 : su a (fun i => ratR.mul (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j)))) (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j))))) =
      su a (fun i => ratR.mul (ratR.add (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) φ i) (kb b (fun i j => Dm R n κ κ' ν (r + i) (a + j)) B i)) (ratR.add (Lm a (fun i j => Lp U R n κ κ' (r + i) (r + j)) φ i) (kb b (fun i j => Dm R n κ κ' ν (r + i) (a + j)) B i))) :=
    su_ext a _ _ (fun i _ => by
      unfold Lm kb
      rw [ratR.add_comm (su b _) (su a _)])
  have q2 : su r (fun i => ratR.mul (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j)))) (ratR.add (su b (fun j => ratR.mul (Dm R n κ κ' ν i (a + j)) (B j))) (su a (fun j => ratR.mul (Lp U R n κ κ' i (r + j)) (φ j))))) =
      su r (fun q => ratR.mul (rq a b (fun q i => Lp U R n κ κ' q (r + i)) (fun q j => Dm R n κ κ' ν q (a + j)) q φ B) (rq a b (fun q i => Lp U R n κ κ' q (r + i)) (fun q j => Dm R n κ κ' ν q (a + j)) q φ B)) :=
    su_ext r _ _ (fun i _ => by
      unfold rq
      rw [ratR.add_comm (su b _) (su a _)])
  rw [q1, q2]
  unfold Tt
  show _ = ratR.add (ratR.add (cB (s := s) U n (Bf a κ' ν B)) _) (ratR.add _ (ratR.mul μ (ratR.add (su n (fun i => nm (s := s) (Bf a κ' ν B i))) (ratR.add (ratR.mul RootLow.t2 (su a (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (φ i)))) (su a (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j))) (φ i)))))))
  generalize cB (s := s) U n (Bf a κ' ν B) = x1
  generalize su n (fun i => nm (s := s) (Bf a κ' ν B i)) = x2
  generalize su a (fun i => ratR.mul (su b (fun j => ratR.mul (Dm R n κ κ' ν (r + i) (a + j)) (B j))) (φ i)) = x3
  generalize su a (fun i => ratR.mul (su a (fun j => ratR.mul (Lp U R n κ κ' (r + i) (r + j)) (φ j))) (φ i)) = x4
  generalize su a _ = x5
  generalize su r _ = x6
  unfold OpHodge.t2 RootLow.t2
  lib_ring
end

end SiteForm
#print axioms SiteForm.dv_e
#print axioms SiteForm.dv_l
#print axioms SiteForm.lp_ln
#print axioms SiteForm.lp_p
#print axioms SiteForm.lp_m
#print axioms SiteForm.s_n
#print axioms SiteForm.lp_e
#print axioms SiteForm.lp_s
#print axioms SiteForm.nm_nn
#print axioms SiteForm.lp_nn
#print axioms SiteForm.dv_m
#print axioms SiteForm.fc_g
#print axioms SiteForm.form
