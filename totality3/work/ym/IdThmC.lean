/-
  ym/IdThmC — T45, G35b-2 (step D2a′): the identity theorem for complex-pair coefficients at the real points
  (0,0), (1,0), …, (n,0): compare real and imaginary parts with IdThmR.idThm_R. Lean 4 core only, no axioms.
-/
import ym.IdThmR
import ym.Fischer

namespace IdThmC

open DetChain LibRing LibSum Homog HomogId CxPair YMChain

variable {R : Type} (K : CRing R)

abbrev CK := CxRing.ring K

theorem mem_map' {A B : Type} (f : A → B) {a : A} : ∀ {l : List A}, a ∈ l → f a ∈ l.map f
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: l, List.Mem.tail _ h => List.Mem.tail _ (mem_map' f (l := l) h)

def ptsC (N : Nat) : List (Cx R) := (IdThmR.pts K N).map (fun r => (r, K.zero))

theorem pw_real (x : R) : ∀ m, pw (CK K) (x, K.zero) m = (pw K x m, K.zero)
  | 0 => rfl
  | m + 1 => by
    show cmul K (pw (CK K) (x, K.zero) m) (x, K.zero) = (K.mul (pw K x m) x, K.zero)
    rw [pw_real x m]; dsimp only [cmul]; congr 1 <;> lib_ring

theorem re_hev (n : Nat) (c : Nat → Cx R) (x : R) :
    (hev (CK K) n c (x, K.zero) (CK K).one).1 = hev K n (fun m => (c m).1) x K.one ∧
    (hev (CK K) n c (x, K.zero) (CK K).one).2 = hev K n (fun m => (c m).2) x K.one := by
  unfold hev
  constructor
  · rw [Fischer.re_sum]
    apply sum_ext; intro m
    show (cmul K (c m) (cmul K (pw (CK K) (x, K.zero) m) (pw (CK K) (CK K).one (n - m)))).1 = _
    rw [pw_real, pw_one, pw_one]
    show (cmul K (c m) (cmul K (pw K x m, K.zero) (K.one, K.zero))).1 = K.mul (c m).1 (K.mul (pw K x m) K.one)
    dsimp only [cmul]; lib_ring
  · have im_sum : ∀ (f : Nat → Cx R) (l : List Nat),
        (sum (toSemi (CK K)) f l).2 = sum (toSemi K) (fun k => (f k).2) l := by
      intro f l
      induction l with
      | nil => rfl
      | cons k l ih =>
        show (cadd K (f k) (sum (toSemi (CK K)) f l)).2 = K.add (f k).2 (sum (toSemi K) (fun k => (f k).2) l)
        rw [← ih]; rfl
    rw [im_sum]
    apply sum_ext; intro m
    show (cmul K (c m) (cmul K (pw (CK K) (x, K.zero) m) (pw (CK K) (CK K).one (n - m)))).2 = _
    rw [pw_real, pw_one, pw_one]
    show (cmul K (c m) (cmul K (pw K x m, K.zero) (K.one, K.zero))).2 = K.mul (c m).2 (K.mul (pw K x m) K.one)
    dsimp only [cmul]; lib_ring

/-- **IdThm for complex-pair coefficients** -/
theorem idThm_C (O : ORing K) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (n : Nat) :
    IdThm (CK K) n (ptsC K (n + 1)) := by
  intro c d h m hm
  have hR := IdThmR.idThm_R K O h1 h10 n
  have h' : ∀ x, x ∈ IdThmR.pts K (n + 1) →
      hev (CK K) n c (x, K.zero) (CK K).one = hev (CK K) n d (x, K.zero) (CK K).one := fun x hx =>
    h (x, K.zero) (mem_map' (fun r => (r, K.zero)) hx)
  have e1 := hR (fun m => (c m).1) (fun m => (d m).1) (fun x hx => by
    rw [← (re_hev K n c x).1, ← (re_hev K n d x).1, h' x hx]) m hm
  have e2 := hR (fun m => (c m).2) (fun m => (d m).2) (fun x hx => by
    rw [← (re_hev K n c x).2, ← (re_hev K n d x).2, h' x hx]) m hm
  show c m = d m
  have ec : c m = ((c m).1, (c m).2) := rfl
  have ed : d m = ((d m).1, (d m).2) := rfl
  rw [ec, ed, e1, e2]

end IdThmC

#print axioms IdThmC.pw_real
#print axioms IdThmC.re_hev
#print axioms IdThmC.idThm_C
