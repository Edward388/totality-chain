/-
  lang/KoszulN — T52 (tool for T21), cycle 803: **the first Koszul homology of a regular sequence vanishes, every length n**.
  For x₀, …, x_(n−1) in a commutative ring with x_k regular modulo (x₀, …, x_(k−1)) for every k < n (Reg x n):
      Σ_(i<n) a_i x_i = 0   ⇒   a_i = Σ_(j<n) b_ij x_j   with b alternating (b_ii = 0, b_ij = −b_ji),
  i.e. every 1-cycle of the Koszul complex is a boundary d₂(Σ b_ij e_i ∧ e_j)  (H₁(x; R) = 0).
  This is the length-n form of DetChain.koszul1_exact / koszul2_H1.
    sm, AB, InI, Reg        finite sums, "for all j < n", ideal membership, regular sequence (recursive, no order lemmas)
    sm_ext, sm_add, sm_mul  sum lemmas;  ab_lt, lt_ne  j < n ⇒ j ≠ n
    koszulH1                the theorem (induction on n: a_n ∈ (x₀…x_(n−1)) by regularity, shift a, extend b by ±c)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import DetChain
import FiniteRecChain
import lib.RingTac
import lib.Semi

namespace KoszulN

open DetChain FiniteRecChain

variable {R : Type} (K : CRing R)

def sm (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sm f n) (f n)

/-- P j for every j < n. -/
def AB (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => AB P n ∧ P n

def InI (x : Nat → R) (n : Nat) (r : R) : Prop := ∃ c : Nat → R, r = sm K (fun j => K.mul (c j) (x j)) n

/-- x₀, …, x_(n−1) is a regular sequence. -/
def Reg (x : Nat → R) : Nat → Prop
  | 0 => True
  | n + 1 => Reg x n ∧ ∀ r, InI K x n (K.mul r (x n)) → InI K x n r

theorem sm_ext (f g : Nat → R) : ∀ n, AB (fun j => f j = g j) n → sm K f n = sm K g n
  | 0, _ => rfl
  | n + 1, ⟨h, e⟩ => by
    show K.add (sm K f n) (f n) = K.add (sm K g n) (g n)
    rw [sm_ext f g n h, e]

theorem sm_all (f g : Nat → R) (h : ∀ j, f j = g j) : ∀ n, sm K f n = sm K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (sm K f n) (f n) = K.add (sm K g n) (g n)
    rw [sm_all f g h n, h n]

theorem sm_add (f g : Nat → R) : ∀ n, sm K (fun j => K.add (f j) (g j)) n = K.add (sm K f n) (sm K g n)
  | 0 => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1 => by
    show K.add (sm K (fun j => K.add (f j) (g j)) n) (K.add (f n) (g n)) = K.add (K.add (sm K f n) (f n)) (K.add (sm K g n) (g n))
    rw [sm_add f g n]
    lib_ring

theorem sm_mul (c : R) (f : Nat → R) : ∀ n, sm K (fun j => K.mul c (f j)) n = K.mul c (sm K f n)
  | 0 => by show K.zero = K.mul c K.zero; lib_ring
  | n + 1 => by
    show K.add (sm K (fun j => K.mul c (f j)) n) (K.mul c (f n)) = K.mul c (K.add (sm K f n) (f n))
    rw [sm_mul c f n]
    lib_ring

theorem ab_mono (P Q : Nat → Prop) (h : ∀ j, P j → Q j) : ∀ n, AB P n → AB Q n
  | 0, _ => trivial
  | n + 1, ⟨hp, e⟩ => ⟨ab_mono P Q h n hp, h n e⟩

theorem ab_two (P Q S : Nat → Prop) (h : ∀ j, P j → Q j → S j) : ∀ n, AB P n → AB Q n → AB S n
  | 0, _, _ => trivial
  | n + 1, ⟨hp, e⟩, ⟨hq, e'⟩ => ⟨ab_two P Q S h n hp hq, h n e e'⟩

theorem ab_lt : ∀ n, AB (fun j => ∃ d, j + d + 1 = n) n
  | 0 => trivial
  | n + 1 => ⟨ab_mono _ _ (fun j ⟨d, hd⟩ => ⟨d + 1, by rw [← hd]; lib_nat⟩) n (ab_lt n), ⟨0, rfl⟩⟩

theorem self_lt : ∀ n d, n + d + 1 = n → False
  | 0, d, h => Nat.noConfusion h
  | n + 1, d, h => self_lt n d (Nat.succ.inj (show n + d + 1 + 1 = n + 1 by rw [← h]; lib_nat))

theorem ab_ne (n : Nat) : AB (fun j => j = n → False) n :=
  ab_mono _ _ (fun j ⟨d, hd⟩ e => self_lt n d (by rw [e] at hd; exact hd)) n (ab_lt n)

/-- the alternating matrix b extended by the column −c and the row c at index n. -/
def ext (b : Nat → Nat → R) (c : Nat → R) (n i j : Nat) : R :=
  if i = n then (if j = n then K.zero else c j) else (if j = n then K.neg (c i) else b i j)

theorem ext_nn (b : Nat → Nat → R) (c : Nat → R) (n : Nat) : ext K b c n n n = K.zero := by
  unfold ext; rw [ite_pos' _ _ (rfl : n = n), ite_pos' _ _ (rfl : n = n)]

theorem ext_nj (b : Nat → Nat → R) (c : Nat → R) (n j : Nat) (hj : j = n → False) : ext K b c n n j = c j := by
  unfold ext; rw [ite_pos' _ _ (rfl : n = n), ite_neg' _ _ hj]

theorem ext_in (b : Nat → Nat → R) (c : Nat → R) (n i : Nat) (hi : i = n → False) : ext K b c n i n = K.neg (c i) := by
  unfold ext; rw [ite_neg' _ _ hi, ite_pos' _ _ (rfl : n = n)]

theorem ext_ij (b : Nat → Nat → R) (c : Nat → R) (n i j : Nat) (hi : i = n → False) (hj : j = n → False) :
    ext K b c n i j = b i j := by
  unfold ext; rw [ite_neg' _ _ hi, ite_neg' _ _ hj]

/-- **H₁ of the Koszul complex of a regular sequence vanishes**, every length n. -/
theorem koszulH1 (x : Nat → R) : ∀ n, Reg K x n → ∀ a : Nat → R, sm K (fun i => K.mul (a i) (x i)) n = K.zero →
    ∃ b : Nat → Nat → R, (∀ i, b i i = K.zero) ∧ (∀ i j, b i j = K.neg (b j i)) ∧
      AB (fun i => a i = sm K (fun j => K.mul (b i j) (x j)) n) n
  | 0, _, _, _ => ⟨fun _ _ => K.zero, fun _ => rfl, fun _ _ => by show K.zero = K.neg K.zero; lib_ring, trivial⟩
  | n + 1, ⟨hreg, hx⟩, a, ha => by
    have ha' : K.add (sm K (fun i => K.mul (a i) (x i)) n) (K.mul (a n) (x n)) = K.zero := ha
    have hneg : sm K (fun j => K.mul (K.neg (a j)) (x j)) n = K.neg (sm K (fun i => K.mul (a i) (x i)) n) := by
      rw [sm_all K (fun j => K.mul (K.neg (a j)) (x j)) (fun j => K.mul (K.neg K.one) (K.mul (a j) (x j)))
        (fun j => by show K.mul (K.neg (a j)) (x j) = K.mul (K.neg K.one) (K.mul (a j) (x j)); lib_ring) n,
        sm_mul K]
      lib_ring
    have hin : InI K x n (K.mul (a n) (x n)) := ⟨fun j => K.neg (a j), by
      rw [hneg]
      calc K.mul (a n) (x n) = K.add (K.add (sm K (fun i => K.mul (a i) (x i)) n) (K.mul (a n) (x n)))
            (K.neg (sm K (fun i => K.mul (a i) (x i)) n)) := by lib_ring
        _ = _ := by rw [ha']; lib_ring⟩
    match hx (a n) hin with
    | ⟨c, hc⟩ =>
      have ha2 : sm K (fun i => K.mul (K.add (a i) (K.mul (c i) (x n))) (x i)) n = K.zero := by
        rw [sm_all K (fun i => K.mul (K.add (a i) (K.mul (c i) (x n))) (x i)) (fun i => K.add (K.mul (a i) (x i)) (K.mul (x n) (K.mul (c i) (x i))))
          (fun i => by show K.mul (K.add (a i) (K.mul (c i) (x n))) (x i) = K.add (K.mul (a i) (x i)) (K.mul (x n) (K.mul (c i) (x i))); lib_ring) n,
          sm_add K, sm_mul K, ← hc]
        calc _ = K.add (sm K (fun i => K.mul (a i) (x i)) n) (K.mul (a n) (x n)) := by lib_ring
          _ = K.zero := ha'
      match koszulH1 x n hreg (fun i => K.add (a i) (K.mul (c i) (x n))) ha2 with
      | ⟨b, hd, hanti, hrow⟩ =>
        refine ⟨ext K b c n, fun i => ?_, fun i j => ?_, ?_⟩
        · by_cases hi : i = n
          · rw [hi]; exact ext_nn K b c n
          · rw [ext_ij K b c n i i hi hi, hd i]
        · by_cases hi : i = n
          · by_cases hj : j = n
            · rw [hi, hj, ext_nn K b c n]; lib_ring
            · rw [hi, ext_nj K b c n j hj, ext_in K b c n j hj, neg_neg' K]
          · by_cases hj : j = n
            · rw [hj, ext_in K b c n i hi, ext_nj K b c n i hi]
            · rw [ext_ij K b c n i j hi hj, ext_ij K b c n j i hj hi]; exact hanti i j
        · refine ⟨?_, ?_⟩
          · refine ab_two _ _ _ (fun i hr hi => ?_) n hrow (ab_ne n)
            show a i = K.add (sm K (fun j => K.mul (ext K b c n i j) (x j)) n) (K.mul (ext K b c n i n) (x n))
            have e : sm K (fun j => K.mul (ext K b c n i j) (x j)) n = sm K (fun j => K.mul (b i j) (x j)) n :=
              sm_ext K _ _ n (ab_mono _ _ (fun j hj => by
                show K.mul (ext K b c n i j) (x j) = K.mul (b i j) (x j)
                rw [ext_ij K b c n i j hi hj]) n (ab_ne n))
            rw [e, ext_in K b c n i hi, ← hr]
            lib_ring
          · show a n = K.add (sm K (fun j => K.mul (ext K b c n n j) (x j)) n) (K.mul (ext K b c n n n) (x n))
            have e : sm K (fun j => K.mul (ext K b c n n j) (x j)) n = sm K (fun j => K.mul (c j) (x j)) n :=
              sm_ext K _ _ n (ab_mono _ _ (fun j hj => by
                show K.mul (ext K b c n n j) (x j) = K.mul (c j) (x j)
                rw [ext_nj K b c n j hj]) n (ab_ne n))
            rw [e, ext_nn K b c n, ← hc]
            lib_ring

end KoszulN

#print axioms KoszulN.sm_ext
#print axioms KoszulN.sm_all
#print axioms KoszulN.sm_add
#print axioms KoszulN.sm_mul
#print axioms KoszulN.ab_mono
#print axioms KoszulN.ab_two
#print axioms KoszulN.ab_lt
#print axioms KoszulN.self_lt
#print axioms KoszulN.ab_ne
#print axioms KoszulN.ext_nn
#print axioms KoszulN.ext_nj
#print axioms KoszulN.ext_in
#print axioms KoszulN.ext_ij
#print axioms KoszulN.koszulH1
