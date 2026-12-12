/-
  ns/TruncCauchy.lean — T37 cycle 1047 (goal G684, piece b2): comparison of two Galerkin truncations. A solves the
  implicit-viscosity scheme on the mode list l (force N_l), B on the sub-truncation l_N = l.filter (|k|_∞ ≤ R).
  With d = A|_N − B on l_N, the enstrophy step of d has the forcing (N_{l_N}(a,a) − N_{l_N}(B,B)) + E,
  E = N_l(A,A) − N_{l_N}(A,A), so (ForceDiff, TruncBound, GronwallSource), given the coefficient bounds α_t ≤ α,
  β_t ≤ ν² and the error bound S_t ≤ S,
    trunc_cauchy   ν^T · Q_d(T) ≤ (ν + hα)^T · (Q_d(0) + T·h·S),
  with Q_d = νZ(d) + hν²A(d) on l_N. S is the truncation-error energy, small for large R (TruncBound); Q_d(0) = 0
  when B starts from A|_N. This is the Cauchy estimate in the truncation for the discrete-time Galerkin scheme.

  Lean 4 core plus ns/RestrStep, ns/TruncBound, ns/ForceDiff, ns/GronwallSource.
-/
import ns.RestrStep
import ns.TruncBound
import ns.GronwallSource

namespace TruncCauchy
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem lsum_le_on {f g : I → R} : ∀ (l : List I), (∀ i, i ∈ l → Le K P (f i) (g i)) → Le K P (lsum K f l) (lsum K g l)
  | [], _ => le_refl' K P _
  | i :: l, h => le_add' K P _ _ _ _ (h i (List.Mem.head _)) (lsum_le_on l (fun j hj => h j (List.Mem.tail _ hj)))

/-- enst_step with the step relation required only on the list -/
theorem enst_step_on (l : List I) (h ν : R) (hh : P.nn h) (hν : P.nn ν) (w : I → R) (hw : ∀ r, P.nn (w r))
    (a' a N : I → V3 R) (hs : ∀ r, r ∈ l → Step K h ν (w r) (a' r) (a r) (N r)) :
    Le K P (K.add (K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a' r) (a' r))) l)))
      (K.add (K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l))
        (K.mul h (lsum K (fun r => dot3 K (N r) (N r)) l))) := by
  have t := lsum_le_on K P _ (fun r hr => mode_step K P h ν (w r) hh hν (hw r) (a' r) (a r) (N r) (hs r hr))
  rw [lsum_add, lsum_add] at t
  have e1 : lsum K (fun r => K.mul (K.mul ν (w r)) (dot3 K (a' r) (a' r))) l
      = K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a' r) (a' r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e2 : lsum K (fun r => K.mul (K.mul h (K.mul (K.mul ν ν) (K.mul (w r) (w r)))) (dot3 K (a' r) (a' r))) l
      = K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (w r) (w r)) (dot3 K (a' r) (a' r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e3 : lsum K (fun r => K.mul (K.mul ν (w r)) (dot3 K (a r) (a r))) l
      = K.mul ν (lsum K (fun r => K.mul (w r) (dot3 K (a r) (a r))) l) := by
    rw [← lsum_mul_left]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have e4 : lsum K (fun r => K.mul h (dot3 K (N r) (N r))) l = K.mul h (lsum K (fun r => dot3 K (N r) (N r)) l) :=
    lsum_mul_left K h _ l
  rw [e1, e2, e3, e4] at t
  exact t

theorem mem_of_mem_filter (inN : I → Bool) (x : I) : ∀ (l : List I), x ∈ l.filter inN → x ∈ l
  | [], h => nomatch h
  | p :: l, h => by
    have e : List.filter inN (p :: l) = cond (inN p) (p :: List.filter inN l) (List.filter inN l) := by
      show (match inN p with | true => p :: List.filter inN l | false => List.filter inN l) = _
      cases inN p <;> rfl
    rw [e] at h
    cases hp : inN p with
    | true =>
      rw [hp] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_of_mem_filter inN x l h')
    | false => rw [hp] at h; exact List.Mem.tail _ (mem_of_mem_filter inN x l h)

theorem pw_filter {β : Type} (kz : I → β) (inN : I → Bool) : ∀ (l : List I),
    List.Pairwise (fun a b => kz a ≠ kz b) l → List.Pairwise (fun a b => kz a ≠ kz b) (l.filter inN)
  | [], _ => List.Pairwise.nil
  | p :: l, hp => by
    cases hp with
    | cons hx hl =>
      have e : List.filter inN (p :: l) = cond (inN p) (p :: List.filter inN l) (List.filter inN l) := by
        show (match inN p with | true => p :: List.filter inN l | false => List.filter inN l) = _
        cases inN p <;> rfl
      rw [e]
      cases inN p with
      | true => exact List.Pairwise.cons (fun y hy => hx y (mem_of_mem_filter inN y l hy)) (pw_filter kz inN l hl)
      | false => exact pw_filter kz inN l hl

/-- the sum over the filtered list of nonnegative terms is at most the sum over the list -/
theorem lsum_filter_le (inN : I → Bool) (f : I → R) (hf : ∀ i, P.nn (f i)) :
    ∀ (l : List I), Le K P (lsum K f (l.filter inN)) (lsum K f l)
  | [] => le_refl' K P _
  | p :: l => by
    have ih := lsum_filter_le inN f hf l
    have e : List.filter inN (p :: l) = cond (inN p) (p :: List.filter inN l) (List.filter inN l) := by
      show (match inN p with | true => p :: List.filter inN l | false => List.filter inN l) = _
      cases inN p <;> rfl
    rw [e]
    cases inN p with
    | true => exact le_add' K P _ _ _ _ (le_refl' K P (f p)) ih
    | false =>
      show Le K P (lsum K f (List.filter inN l)) (K.add (f p) (lsum K f l))
      cases ih with
      | intro d hd => exact ⟨K.add d (f p), P.nn_add _ _ hd.1 (hf p), by rw [← hd.2]; lib_ring⟩

end Gen

section Main
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def two' : R := K.add K.one K.one
def Zl (kz : I → Mode) (L : List I) (u : I → V3 R) : R := lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) L
def Al (kz : I → Mode) (L : List I) (u : I → V3 R) : R :=
  lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) L
def C1' (R' : Nat) : R := K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1)))
def C2' (R' t0 : Nat) : R := K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
  (K.mul (castN K 135) (iv K inv (R' + 1)))

/-- error energy bound (TruncBound.err_bound right-hand side) -/
def EB (kz : I → Mode) (l : List I) (Rc R' t0 : Nat) (ι : R) (A : I → V3 R) : R :=
  K.add
    (K.mul (two' K) (K.add
      (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (Zl K kz l (hiF K (lowB Rc kz) A)) (K.mul (C1' K inv R') (Zl K kz l A)))))
      (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (Al K kz l (hiF K (lowB Rc kz) A)) (K.mul (C2' K inv R' t0) (Zl K kz l A)))))))
    (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (Al K kz l A) (K.mul (castN K 135) (Zl K kz l (hiF K (lowB Rc kz) A))))))

def alph (kz : I → Mode) (L : List I) (R' : Nat) (ι : R) (a B : I → V3 R) : R :=
  K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') (Zl K kz L a))))
    (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) (Al K kz L B))))
def bet (kz : I → Mode) (L : List I) (R' t0 : Nat) (ι : R) (a : I → V3 R) : R :=
  K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) (Zl K kz L a)))

theorem sq2' (G X E : V3 R) (hx : G.x = K.add X.x E.x) (hy : G.y = K.add X.y E.y) (hz : G.z = K.add X.z E.z) :
    Le K O.toCone (dot3 K G G) (K.add (K.mul (two' K) (dot3 K X X)) (K.mul (two' K) (dot3 K E E))) := by
  have e : G = add3 K X E := v3_ext _ _ hx hy hz
  rw [e]; exact sq2 K O X E

set_option maxRecDepth 200000 in
include mul_inv h10 in
theorem trunc_cauchy (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν α S : R) (hh : O.nn h) (hν : O.nn ν) (hα0 : O.nn α) (hS0 : O.nn S) (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (hα : ∀ t, Le K O.toCone (alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t)) α)
    (hβ : ∀ t, Le K O.toCone (bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t))) (K.mul ν ν))
    (hS : ∀ t, Le K O.toCone (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) S) (T : Nat) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h α)) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h S)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (L : List I) (u : I → V3 R), O.nn (Zl K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) L
  have hAn : ∀ (L : List I) (u : I → V3 R), O.nn (Al K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have hdN := pw_filter kz (lowB Rc kz) l hd
  have hMN : ∀ p, p ∈ l.filter (lowB Rc kz) → nrm (kz p) ≤ M + 1 := fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)
  have hSn : ∀ t, O.nn (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) := fun t =>
    O.nn_mul _ _ n2 (O.nn_add _ _
      (O.nn_mul _ _ n2 (O.nn_add _ _
        (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hZn _ _) (O.nn_mul _ _ nC1 (hZn _ _)))))
        (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hAn _ _) (O.nn_mul _ _ nC2 (hZn _ _)))))))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (hAn _ _) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hZn _ _))))))
  refine gronwall_src K O ν h α S _ _ (fun t => alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t))
    (fun t => bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t)))
    (fun t => K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) hν hh hα0 hS0 (fun t => hAn _ _)
    (fun t => O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ nC1 (hZn _ _))))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn _ _)))))
    hα hSn
    hS hβ (fun t => hZn _ _) ?_ T
  intro s
  have hsd : ∀ r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r)
      (dF K (restr K (lowB Rc kz) (A (s + 1))) (B (s + 1)) r) (dF K (restr K (lowB Rc kz) (A s)) (B s) r)
      (sub3 K (add3 K (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r)
          (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
            (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)))
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r)) := fun r hr =>
    step_sub K h ν (wt K kz r) _ _ _ _ _ _
      (restr_step K l (lowB Rc kz) (TriadSparse.delta K kz) ι h ν (wt K kz) (kv K kz) A hA s r
        (mem_filter_true (lowB Rc kz) r l hr)) (hB s r hr)
  have es := enst_step_on K O.toCone (l.filter (lowB Rc kz)) h ν hh hν (wt K kz) hw _ _ _ hsd
  -- |G|² ≤ 2|X|² + 2|E|²
  have hG := lsum_le_on K O.toCone (l.filter (lowB Rc kz)) (fun r _ => sq2' K O
    (sub3 K (add3 K (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r)
          (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
            (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)))
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r))
    (sub3 K (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) (A s)) (restr K (lowB Rc kz) (A s)) r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B s) (B s) r))
    (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))
    (by show K.add (K.add _ (K.add _ (K.neg _))) (K.neg _) = K.add (K.add _ (K.neg _)) (K.add _ (K.neg _)); lib_ring)
    (by show K.add (K.add _ (K.add _ (K.neg _))) (K.neg _) = K.add (K.add _ (K.neg _)) (K.add _ (K.neg _)); lib_ring)
    (by show K.add (K.add _ (K.add _ (K.neg _))) (K.neg _) = K.add (K.add _ (K.neg _)) (K.add _ (K.neg _)); lib_ring))
  rw [lsum_add, lsum_mul_left, lsum_mul_left] at hG
  have fd := force_diff K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdN h1 M hMN R' t0 hRM ι (restr K (lowB Rc kz) (A s)) (B s)
  have eb0 := lsum_filter_le K O.toCone (lowB Rc kz)
    (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))
      (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r)
        (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (A s) (A s) r))) (fun _ => dot3_nn K O.toCone _) l
  have eb := le_trans' K O.toCone _ _ _ eb0 (err_bound K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι (A s))
  have sum := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (two' K) _ _ n2 fd) (le_mul_nn K O.toCone (two' K) _ _ n2 eb)
  have hb := le_mul_nn K O.toCone h _ _ hh (le_trans' K O.toCone _ _ _ hG sum)
  have st := le_trans' K O.toCone _ _ _ es (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st ⟨K.zero, O.nn_zero, ?_⟩
  unfold alph bet EB two' Zl Al C1' C2'
  generalize castN K 135 = c135
  generalize castN K (cube R') = cb
  generalize iv K inv (R' + 1) = ivR
  generalize inv (castN K (t0 + 1)) = it
  generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K (restr K (lowB Rc kz) (A s)) (B s) p)
    (dF K (restr K (lowB Rc kz) (A s)) (B s) p))) (List.filter (lowB Rc kz) l) = Zd
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (dF K (restr K (lowB Rc kz) (A s)) (B s) p)
    (dF K (restr K (lowB Rc kz) (A s)) (B s) p))) (List.filter (lowB Rc kz) l) = Ad
  generalize lsum K (fun q => K.mul (wt K kz q) (dot3 K (restr K (lowB Rc kz) (A s) q) (restr K (lowB Rc kz) (A s) q)))
    (List.filter (lowB Rc kz) l) = Za
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (B s p) (B s p))) (List.filter (lowB Rc kz) l) = AB
  generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rc kz) (A s) p) (hiF K (lowB Rc kz) (A s) p))) l = Zh
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rc kz) (A s) p) (hiF K (lowB Rc kz) (A s) p))) l = Ah
  generalize lsum K (fun q => K.mul (wt K kz q) (dot3 K (A s q) (A s q))) l = ZA
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (A s p) (A s p))) l = AA
  lib_ring

end Main

end TruncCauchy

#print axioms TruncCauchy.lsum_le_on
#print axioms TruncCauchy.enst_step_on
#print axioms TruncCauchy.pw_filter
#print axioms TruncCauchy.lsum_filter_le
#print axioms TruncCauchy.trunc_cauchy
