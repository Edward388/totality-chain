/-
  lib/acc/AccSmolCount.lean — T46 shared library, P vs NP cell 5' (round 229, route (ii)): **Smolensky's counting
  theorem over F_3**. If a ±1-multilinear polynomial P of shifted degree e agrees modulo 3 with the parity par on a
  duplicate-free list S of inputs of length k, then for any a + b ≥ k + 1 with a ≤ D and e + b ≤ D + 1,
  |S| ≤ nm k D, the number of monomials of degree < D (smol_count). Proof: every value vector v ∈ {0,1,2}^|S| is
  the function g = A + par·B (parity split) on S, which equals Q = A + P·B there; Q has shifted degree D, so v is the
  value vector of the read-back of the coefficient list cl k D Q ∈ allV (nm k D); the surjection count gives
  3^|S| ≤ 3^(nm k D).
    beqB, beqB_eq, beqB_refl, NdB, gS, gS_ne, map_congr_mem, map_gS, allV_len, allV_lt, degZ_succ, degZ_le, degZ_add,
    degZ_mul, cong_mulR, appN_nil, smol_count
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYCoef

namespace LibAccSmolCount
open LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccSurjCount LibAccResid3 LibAccYCoef

def beqB : List Bool → List Bool → Bool
  | [], [] => true
  | a :: u, b :: v => (a == b) && beqB u v
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem bb_eq : ∀ a b : Bool, (a == b) = true → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem beqB_eq : ∀ u v : List Bool, beqB u v = true → u = v
  | [], [], _ => rfl
  | a :: u, b :: v, h => by
    have h' : ((a == b) && beqB u v) = true := h
    match e1 : (a == b), e2 : beqB u v with
    | true, true => rw [bb_eq a b e1, beqB_eq u v e2]
    | true, false => rw [e1, e2] at h'; exact Bool.noConfusion h'
    | false, _ => rw [e1] at h'; exact Bool.noConfusion h'
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

theorem bb_refl : ∀ a : Bool, (a == a) = true
  | false => rfl
  | true => rfl

theorem beqB_refl : ∀ u : List Bool, beqB u u = true
  | [] => rfl
  | a :: u => by
    show ((a == a) && beqB u u) = true
    rw [bb_refl a, beqB_refl u]; rfl

def NdB : List (List Bool) → Prop
  | [] => True
  | s :: S => (s ∈ S → False) ∧ NdB S

/-- the function taking the value v_i on the i-th input of S. -/
def gS : List (List Bool) → List Nat → List Bool → Int
  | s :: S, a :: v, x => match beqB s x with
    | true => Int.ofNat a
    | false => gS S v x
  | [], _, _ => 0
  | _ :: _, [], _ => 0

theorem gS_ne (s : List Bool) (S : List (List Bool)) (a : Nat) (v : List Nat) (x : List Bool) (h : x ≠ s) :
    gS (s :: S) (a :: v) x = gS S v x := by
  show (match beqB s x with | true => Int.ofNat a | false => gS S v x) = gS S v x
  match e : beqB s x with
  | true => exact absurd (beqB_eq s x e).symm h
  | false => rfl

theorem map_congr_mem {β : Type} (f g : List Bool → β) : ∀ (S : List (List Bool)), (∀ x, x ∈ S → f x = g x) →
    S.map f = S.map g
  | [], _ => rfl
  | s :: S, h => by
    show f s :: S.map f = g s :: S.map g
    rw [h s (List.Mem.head _), map_congr_mem f g S (fun x hx => h x (List.Mem.tail _ hx))]

theorem map_gS : ∀ (S : List (List Bool)) (v : List Nat), NdB S → v.length = S.length → (∀ a, a ∈ v → a < 3) →
    S.map (fun x => r3 (gS S v x)) = v
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | s :: S, a :: v, hn, hl, h3 => by
    show r3 (gS (s :: S) (a :: v) s) :: S.map (fun x => r3 (gS (s :: S) (a :: v) x)) = a :: v
    have e0 : gS (s :: S) (a :: v) s = Int.ofNat a := by
      unfold gS; rw [beqB_refl s]
    rw [e0, map_congr_mem (fun x => r3 (gS (s :: S) (a :: v) x)) (fun x => r3 (gS S v x)) S
      (fun x hx => by
        show r3 (gS (s :: S) (a :: v) x) = r3 (gS S v x)
        rw [gS_ne s S a v x (fun e => hn.1 (e ▸ hx))]),
      map_gS S v hn.2 (Nat.succ.inj hl) (fun b hb => h3 b (List.Mem.tail _ hb))]
    rw [show r3 (Int.ofNat a) = a from r3_nat (h3 a (List.Mem.head _))]

theorem allV_len : ∀ (m : Nat) (v : List Nat), v ∈ allV m → v.length = m
  | 0, _, List.Mem.head _ => rfl
  | m + 1, v, h => by
    have hh : v ∈ (allV m).map (fun w => 0 :: w) ++ ((allV m).map (fun w => 1 :: w) ++ (allV m).map (fun w => 2 :: w)) := h
    have aux : ∀ c, v ∈ (allV m).map (fun w => c :: w) → v.length = m + 1 := fun c hc => by
      obtain ⟨w, hw, e⟩ := mem_cons_map c (allV m) v hc
      rw [e]; exact congrArg Nat.succ (allV_len m w hw)
    match memA_or _ _ v hh with
    | Or.inl h1 => exact aux 0 h1
    | Or.inr h2 => match memA_or _ _ v h2 with
      | Or.inl h3 => exact aux 1 h3
      | Or.inr h4 => exact aux 2 h4

theorem allV_lt : ∀ (m : Nat) (v : List Nat), v ∈ allV m → ∀ a, a ∈ v → a < 3
  | 0, _, List.Mem.head _, _, ha => nomatch ha
  | m + 1, v, h, a, ha => by
    have hh : v ∈ (allV m).map (fun w => 0 :: w) ++ ((allV m).map (fun w => 1 :: w) ++ (allV m).map (fun w => 2 :: w)) := h
    have aux : ∀ c, c < 3 → v ∈ (allV m).map (fun w => c :: w) → a < 3 := fun c hc3 hc => by
      obtain ⟨w, hw, e⟩ := mem_cons_map c (allV m) v hc
      rw [e] at ha
      match ha with
      | List.Mem.head _ => exact hc3
      | List.Mem.tail _ hw' => exact allV_lt m w hw a hw'
    match memA_or _ _ v hh with
    | Or.inl h1 => exact aux 0 (by decide) h1
    | Or.inr h2 => match memA_or _ _ v h2 with
      | Or.inl h3 => exact aux 1 (by decide) h3
      | Or.inr h4 => exact aux 2 (by decide) h4

theorem degZ_succ (k : Nat) (p : YP k) : ∀ d, DegZ k d p → DegZ k (d + 1) p
  | 0, h => zr_deg k 0 p h
  | d + 1, h => deg_mono k d p h

theorem degZ_le (k : Nat) (p : YP k) (d : Nat) (h : DegZ k d p) : ∀ n, DegZ k (d + n) p
  | 0 => h
  | n + 1 => degZ_succ k p (d + n) (degZ_le k p d h n)

theorem degZ_add (k : Nat) : ∀ (d : Nat) (p q : YP k), DegZ k d p → DegZ k d q → DegZ k d (addP k p q)
  | 0, _, _, hp, hq => zr_add k _ _ hp hq
  | d + 1, _, _, hp, hq => deg_add k d _ _ hp hq

theorem degZ_mul (k : Nat) (e : Nat) : ∀ (b : Nat) (p q : YP k), DegZ k (e + 1) p → DegZ k b q →
    DegZ k (e + b) (mulP k p q)
  | 0, p, q, _, hq => degZ_zr k _ (zr_mulR k p q hq) _
  | _ + 1, p, q, hp, hq => deg_mul k e _ p q hp hq

theorem cong_mulR (c : Int) {a b : Int} (h : Cong a b) : Cong (a * c) (b * c) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t * c, ?_⟩
  have e : a * c - b * c = (a - b) * c := by lib_int
  rw [e, ht]; lib_int

theorem appN_nil : ∀ (A : List Nat), A ++ [] = A
  | [] => rfl
  | a :: A => congrArg (List.cons a) (appN_nil A)

/-- **Smolensky's counting theorem over F_3.** -/
theorem smol_count (k a b e D : Nat) (hab : k + 1 ≤ a + b) (ha : a ≤ D) (hb : e + b ≤ D + 1)
    (P : YP k) (hP : DegZ k e P) (S : List (List Bool)) (hS : NdB S) (hl : ∀ x, x ∈ S → x.length = k)
    (hc : ∀ x, x ∈ S → Cong (evL k P x) (parL x)) : S.length ≤ nm k D := by
  have key : ∀ v, v ∈ allV S.length → ∃ c, c ∈ allV (nm k D) ∧
      S.map (fun x => r3 (evL k (mkR k D c).1 x)) = v := by
    intro v hv
    obtain ⟨A, B, hA, hB, hsp⟩ := split k a b hab (gS S v)
    obtain ⟨n1, e1⟩ := Nat.le.dest ha
    have d1 : DegZ k D A := by rw [← e1]; exact degZ_le k A a hA n1
    have d2 : DegZ k D (mulP k P B) := by
      match e, hP, hb with
      | 0, hP, _ => exact degZ_zr k _ (zr_mulL k P B hP) _
      | e' + 1, hP, hb =>
        have hb' : e' + b ≤ D := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.succ_add e' b).symm) hb)
        obtain ⟨n2, e2⟩ := Nat.le.dest hb'
        rw [← e2]
        exact degZ_le k _ _ (degZ_mul k e' b P B hP hB) n2
    have hQ : DegZ k D (addP k A (mulP k P B)) := degZ_add k D A _ d1 d2
    have mk := mkR_cl k D _ [] hQ
    rw [appN_nil] at mk
    refine ⟨cl k D (addP k A (mulP k P B)), cl_mem k D _, ?_⟩
    rw [map_congr_mem (fun x => r3 (evL k (mkR k D (cl k D (addP k A (mulP k P B)))).1 x)) (fun x => r3 (gS S v x)) S
      (fun x hx => by
        show r3 (evL k (mkR k D (cl k D (addP k A (mulP k P B)))).1 x) = r3 (gS S v x)
        apply r3_eq
        refine cong_trans (ev_congP k _ _ x mk.2) ?_
        rw [ev_add, ev_mul]
        exact cong_trans (cong_add (cong_refl _) (cong_mulR _ (hc x hx))) (hsp x (hl x hx)))]
    exact map_gS S v hS (allV_len _ v hv) (allV_lt _ v hv)
  have hcnt := surj_count (fun c => S.map (fun x => r3 (evL k (mkR k D c).1 x))) (allV (nm k D)) (allV S.length)
    (nd_allV S.length) (fun v hv => match key v hv with | ⟨c, hcm, he⟩ => ⟨c, hcm, he⟩)
  rw [len_allV, len_allV] at hcnt
  exact pow3_le _ _ hcnt

end LibAccSmolCount

#print axioms LibAccSmolCount.bb_eq
#print axioms LibAccSmolCount.beqB_eq
#print axioms LibAccSmolCount.bb_refl
#print axioms LibAccSmolCount.beqB_refl
#print axioms LibAccSmolCount.gS_ne
#print axioms LibAccSmolCount.map_congr_mem
#print axioms LibAccSmolCount.map_gS
#print axioms LibAccSmolCount.allV_len
#print axioms LibAccSmolCount.allV_lt
#print axioms LibAccSmolCount.degZ_succ
#print axioms LibAccSmolCount.degZ_le
#print axioms LibAccSmolCount.degZ_add
#print axioms LibAccSmolCount.degZ_mul
#print axioms LibAccSmolCount.cong_mulR
#print axioms LibAccSmolCount.appN_nil
#print axioms LibAccSmolCount.smol_count
