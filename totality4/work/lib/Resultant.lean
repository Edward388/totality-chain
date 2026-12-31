/-
  lib/Resultant.lean — T46 shared library, cycle 243: the resultant (product-of-roots form).

  commutative ring K, root list rs of f = Π_{r ∈ rs} (x − r), and a polynomial g (coefficient list, LibPoly.ev):
    res g rs           Res(f, g) = Π_{r ∈ rs} g(r)
    res_zero_of        r ∈ rs, g(r) = 0 ⇒ Res = 0
    common_root        no zero divisors, 1 ≠ 0: Res = 0 ⇒ ∃ r ∈ rs, g(r) = 0
    res_mul            Res(f, g h) = Res(f, g) Res(f, h)
    res_ext            g = g' on rs (e.g. g ≡ g' mod f) ⇒ equal Res
    dprod rs ss        Π_{r} Π_{s} (r − s)
    res_split          g(x) = Π_{s ∈ ss} (x − s) ⇒ Res(f, g) = dprod rs ss
    dprod_swap         dprod rs ss = (−1)^(|rs||ss|) dprod ss rs
  Lean 4 core only, no axioms.
-/
import lib.PolyFactor
import lib.Fermat
import lib.Euler

namespace LibResultant
open DetChain LibRing LibPoly LibPolyFactor

variable {R : Type} (K : CRing R)

def res (g : List R) : List R → R
  | [] => K.one
  | r :: rs => K.mul (ev K g r) (res g rs)

theorem res_zero_of (g : List R) : ∀ (rs : List R) (r : R), r ∈ rs → ev K g r = K.zero → res K g rs = K.zero
  | [], _, h, _ => nomatch h
  | a :: rs, r, h, e => by
    show K.mul (ev K g a) (res K g rs) = K.zero
    cases h with
    | head => rw [e]; lib_ring
    | tail _ h' => rw [res_zero_of g rs r h' e]; lib_ring

theorem common_root (hK : NoZD K) (h10 : K.one ≠ K.zero) (g : List R) :
    ∀ rs : List R, res K g rs = K.zero → ∃ r, r ∈ rs ∧ ev K g r = K.zero
  | [], h => absurd h h10
  | a :: rs, h => by
    cases hK _ _ h with
    | inl e => exact ⟨a, .head _, e⟩
    | inr e =>
      obtain ⟨r, hr, er⟩ := common_root hK h10 g rs e
      exact ⟨r, .tail _ hr, er⟩

theorem res_mul (g h : List R) : ∀ rs : List R, res K (mulP K g h) rs = K.mul (res K g rs) (res K h rs)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | a :: rs => by
    show K.mul (ev K (mulP K g h) a) (res K (mulP K g h) rs) = K.mul (K.mul (ev K g a) (res K g rs)) (K.mul (ev K h a) (res K h rs))
    rw [ev_mulP, res_mul g h rs]; lib_ring

theorem res_ext (g g' : List R) : ∀ rs : List R, (∀ r, r ∈ rs → ev K g r = ev K g' r) → res K g rs = res K g' rs
  | [], _ => rfl
  | a :: rs, h => by
    show K.mul (ev K g a) (res K g rs) = K.mul (ev K g' a) (res K g' rs)
    rw [h a (.head _), res_ext g g' rs (fun r hr => h r (.tail _ hr))]

/-- Π_{r ∈ rs} Π_{s ∈ ss} (r − s). -/
def dprod (ss : List R) : List R → R
  | [] => K.one
  | r :: rs => K.mul (prodX K r ss) (dprod ss rs)

theorem res_split (g ss : List R) (hg : ∀ x, ev K g x = prodX K x ss) :
    ∀ rs : List R, res K g rs = dprod K ss rs
  | [] => rfl
  | a :: rs => by
    show K.mul (ev K g a) (res K g rs) = K.mul (prodX K a ss) (dprod K ss rs)
    rw [hg a, res_split g ss hg rs]

/-- A single row: Π_s (s − r). -/
def rowR (r : R) : List R → R
  | [] => K.one
  | s :: ss => K.mul (sub K s r) (rowR r ss)

/-- Π_s (r − s) = (−1)^|ss| Π_s (s − r). -/
theorem prodX_flip (r : R) : ∀ ss : List R, prodX K r ss = K.mul (pw K (K.neg K.one) ss.length) (rowR K r ss)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | s :: ss => by
    show K.mul (sub K r s) (prodX K r ss) = K.mul (K.mul (pw K (K.neg K.one) ss.length) (K.neg K.one)) (K.mul (sub K s r) (rowR K r ss))
    rw [prodX_flip r ss]; unfold sub; lib_ring

/-! ## Swapping the order of a double product -/

def pr {A : Type} (f : A → R) : List A → R
  | [] => K.one
  | a :: l => K.mul (f a) (pr f l)

theorem pr_mul {A : Type} (f g : A → R) : ∀ l : List A, pr K (fun a => K.mul (f a) (g a)) l = K.mul (pr K f l) (pr K g l)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | a :: l => by
    show K.mul (K.mul (f a) (g a)) (pr K (fun a => K.mul (f a) (g a)) l) = K.mul (K.mul (f a) (pr K f l)) (K.mul (g a) (pr K g l))
    rw [pr_mul f g l]; lib_ring

theorem pr_const {A : Type} (c : R) : ∀ l : List A, pr K (fun _ => c) l = pw K c l.length
  | [] => rfl
  | a :: l => by
    show K.mul c (pr K (fun _ => c) l) = K.mul (pw K c l.length) c
    rw [pr_const c l]; lib_ring

theorem pr_ext {A : Type} (f g : A → R) (h : ∀ a, f a = g a) : ∀ l : List A, pr K f l = pr K g l
  | [] => rfl
  | a :: l => by show K.mul (f a) (pr K f l) = K.mul (g a) (pr K g l); rw [h a, pr_ext f g h l]

theorem pr_swap {A B : Type} (F : A → B → R) (ss : List B) :
    ∀ rs : List A, pr K (fun r => pr K (fun s => F r s) ss) rs = pr K (fun s => pr K (fun r => F r s) rs) ss
  | [] => by rw [show pr K (fun s => pr K (fun r => F r s) ([] : List A)) ss = pr K (fun _ => K.one) ss from rfl, pr_const, LibFermat.pw_one]; rfl
  | a :: rs => by
    show K.mul (pr K (fun s => F a s) ss) (pr K (fun r => pr K (fun s => F r s) ss) rs)
      = pr K (fun s => K.mul (F a s) (pr K (fun r => F r s) rs)) ss
    rw [pr_swap F ss rs, pr_mul]

theorem prodX_pr (x : R) : ∀ ss : List R, prodX K x ss = pr K (fun s => sub K x s) ss
  | [] => rfl
  | s :: ss => by show K.mul (sub K x s) (prodX K x ss) = K.mul (sub K x s) (pr K (fun s => sub K x s) ss); rw [prodX_pr x ss]

theorem dprod_pr (ss : List R) : ∀ rs : List R, dprod K ss rs = pr K (fun r => pr K (fun s => sub K r s) ss) rs
  | [] => rfl
  | r :: rs => by
    show K.mul (prodX K r ss) (dprod K ss rs) = K.mul (pr K (fun s => sub K r s) ss) (pr K (fun r => pr K (fun s => sub K r s) ss) rs)
    rw [prodX_pr, dprod_pr ss rs]

/-- **dprod rs ss = (−1)^(|rs||ss|) dprod ss rs** (Res(f,g) and Res(g,f)). -/
theorem dprod_swap (rs ss : List R) :
    dprod K ss rs = K.mul (pw K (K.neg K.one) (rs.length * ss.length)) (dprod K rs ss) := by
  rw [dprod_pr, dprod_pr]
  have flip : ∀ r, pr K (fun s => sub K r s) ss = K.mul (pw K (K.neg K.one) ss.length) (pr K (fun s => sub K s r) ss) := by
    intro r
    rw [← pr_const K (K.neg K.one) ss, ← pr_mul]
    apply pr_ext; intro s; unfold sub; lib_ring
  rw [pr_ext K _ _ flip, pr_mul, pr_const, ← LibEuler.pw_mul_r, Nat.mul_comm ss.length,
    pr_swap K (fun r s => sub K s r) ss rs]

end LibResultant

#print axioms LibResultant.res_zero_of
#print axioms LibResultant.common_root
#print axioms LibResultant.res_mul
#print axioms LibResultant.res_ext
#print axioms LibResultant.res_split
#print axioms LibResultant.prodX_flip
#print axioms LibResultant.pr_swap
#print axioms LibResultant.dprod_swap

#print axioms LibResultant.pr_mul
#print axioms LibResultant.pr_const
#print axioms LibResultant.pr_ext
#print axioms LibResultant.prodX_pr
#print axioms LibResultant.dprod_pr
