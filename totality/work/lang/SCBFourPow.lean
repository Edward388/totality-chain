/-
  lang/SCBFourPow — SC_MAP step S11-B6 (Fourier route): the Fourier map conjugates every power of L to a power of Λ.
  With L^k, Λ^k the iterates of lang/SCBExtSl2.Lg, Λg (Lk, Λk) and the signed Fourier map F of lang/SCBFourSg:
      F L^k F = ε_k Λ^k        on valid digit lists, ε_0 = (−1)^g, ε_(k+1) = (−1)^(g−1) (−1)^g ε_k        (four_pow)
  by induction from F L F = (−1)^(g−1) Λ (fourS_conj) and F F = (−1)^g (lang/SCBFourInv), writing L^k F f again as F
  of a vector (fs_fs). So the Lefschetz operators L^k : H^(g−k) → H^(g+k) and their duals Λ^k correspond under F, the
  form in which the algebraicity of F (still open: B6) would give the algebraicity of every Λ^k.
    ph_lt, valid_phs, bx_comm, cn_comm, fs_fs, Lk, Λk, es, four_pow
  Lean 4 core plus lang/SCBFourInv and lang/SCBFourDual; proofs by hand, no axioms.
-/
import lang.SCBFourInv
import lang.SCBFourDual

namespace SCBFourPow

open DetChain LibRing SCBExtSl2 SCBExtEnc SCBExtNat SCBFourSg SCBFourInv SCBFourDual

theorem ph_lt : ∀ d, d < 4 → ph d < 4
  | 0, _ => lt_3_4
  | 1, _ => lt_2_4
  | 2, _ => lt_1_4
  | 3, _ => lt_0_4
  | n + 4, h => (lt4_absurd n h).elim

theorem valid_phs : ∀ g s, Valid g s → Valid g (phs s)
  | 0, [], _ => True.intro
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: t, h => by
    have hv : d < 4 ∧ Valid g t := h
    exact And.intro (ph_lt d hv.1) (valid_phs g t hv.2)

theorem bx_comm : ∀ a b : Bool, bx a b = bx b a := by
  intro a b
  cases a <;> cases b <;> rfl

section
variable {R : Type} (K : CRing R)

theorem cn_comm (a b : Bool) (x : R) : cn K a (cn K b x) = cn K b (cn K a x) := by
  rw [← cn_bx, ← cn_bx, bx_comm]

/-- a vector is F of (−1)^g F of itself, on valid lists. -/
theorem fs_fs (g : Nat) (X : List Nat → R) (u : List Nat) (hu : Valid g u) :
    X u = Fs K (fun v => cn K (pg g) (Fs K X v)) u := by
  show X u = cn K (par (phs u)) (cn K (pg g) (Fs K X (phs u)))
  rw [cn_comm K (par (phs u)) (pg g)]
  show X u = cn K (pg g) (Fs K (Fs K X) u)
  rw [four_inv K g X u hu, cn_cn]

/-- L^k. -/
def Lk (g : Nat) : Nat → (List Nat → R) → List Nat → R
  | 0, f => f
  | k + 1, f => Lg K g (Lk g k f)

/-- Λ^k. -/
def Λk (g : Nat) : Nat → (List Nat → R) → List Nat → R
  | 0, f => f
  | k + 1, f => Λg K g (Λk g k f)

end

/-- the sign of F L^k F against Λ^k. -/
def es (g : Nat) : Nat → Bool
  | 0 => pg g
  | k + 1 => bx (bx (sgn g) (pg g)) (es g k)

section
variable {R : Type} (K : CRing R)

/-- **F L^k F = ε_k Λ^k on valid lists.** -/
theorem four_pow (g : Nat) : ∀ k (f : List Nat → R) s, Valid g s → Fs K (Lk K g k (Fs K f)) s = cn K (es g k) (Λk K g k f s)
  | 0, f, s, hs => four_inv K g f s hs
  | k + 1, f, s, hs => by
    have ih : ∀ u, Valid g u → Fs K (Lk K g k (Fs K f)) u = cn K (es g k) (Λk K g k f u) :=
      fun u hu => four_pow g k f u hu
    have h1 : Lg K g (Lk K g k (Fs K f)) (phs s)
        = Lg K g (Fs K (fun v => cn K (pg g) (Fs K (Lk K g k (Fs K f)) v))) (phs s) :=
      Lg_extV K g _ _ (fun u hu => fs_fs K g (Lk K g k (Fs K f)) u hu) (phs s) (valid_phs g s hs)
    have h2 : Fs K (Lk K g (k + 1) (Fs K f)) s
        = Fs K (Lg K g (Fs K (fun v => cn K (pg g) (Fs K (Lk K g k (Fs K f)) v)))) s := by
      show cn K (par (phs s)) (Lg K g (Lk K g k (Fs K f)) (phs s)) = cn K (par (phs s)) (Lg K g _ (phs s))
      rw [h1]
    have h3 : Λg K g (Fs K (Lk K g k (Fs K f))) s = Λg K g (fun v => cn K (es g k) (Λk K g k f v)) s :=
      Λg_extV K g _ _ ih s hs
    rw [h2, fourS_conj K g _ s hs, Λg_cn K g _ (pg g) s, h3, Λg_cn K g _ (es g k) s, ← cn_bx, ← cn_bx]
    rfl

end

end SCBFourPow

#print axioms SCBFourPow.ph_lt
#print axioms SCBFourPow.valid_phs
#print axioms SCBFourPow.bx_comm
#print axioms SCBFourPow.cn_comm
#print axioms SCBFourPow.fs_fs
#print axioms SCBFourPow.Lk
#print axioms SCBFourPow.Λk
#print axioms SCBFourPow.es
#print axioms SCBFourPow.four_pow
