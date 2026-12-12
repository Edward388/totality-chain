/-
  T153 ((infinity,1)-categories), part 44. found/IC44 — inner horns of
  S = N^hc(Kan), IV: face values compose (desc_comp: if c_t = 1 then the
  value on (a, b) is the value on (t, b) of the value on (a, t), by the
  composition law of the describing face), and the maps phi_ab for
  (a, b) /= (0, n+2) chosen as face values (Phi1, in the classical point).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC43

namespace Found

namespace IC

open Simp

universe w

section phi1

variable {n k : Nat} (h : Horn (SpS.{w}) n k) (hk0 : 0 < k) (hk : k < n + 2)

/-- face values compose along a coordinate equal to 1 -/
theorem desc_comp {a t b q : Nat} {c : Nat → DHom q 1} {x : ((Xv h a).obj (q : Nat)).car}
    {y : ((Xv h b).obj (q : Nat)).car} {y1 : ((Xv h t).obj (q : Nat)).car} {y2 : ((Xv h b).obj (q : Nat)).car}
    (hat : a < t) (htb : t < b) (hc : ∀ r, r ≤ q → (c t).f r = 1)
    (hd : Desc h hk0 hk a b q c x y) (hd1 : Desc h hk0 hk a t q c x y1) (hd2 : Desc h hk0 hk t b q c y1 y2) :
    ((Xv h b).obj (q : Nat)).eqv y y2 :=
  match hd with
  | ⟨s, a1, b1, hs, hsk, h1, h2, ea, eb, hz, hv⟩ =>
    have nts : t ≠ s := fun e => by
      have e0 := hz (e ▸ hat) (e ▸ htb) 0 (Nat.zero_le q)
      rw [← e, hc 0 (Nat.zero_le q)] at e0
      exact Nat.noConfusion e0
    have et : sk s (dg (Nat.pred s) t) = t := sk_dg nts
    have l1 : a1 < dg (Nat.pred s) t := lt_of_sk_lt s (by rw [ea, et]; exact hat)
    have l2 : dg (Nat.pred s) t < b1 := lt_of_sk_lt s (by rw [eb, et]; exact htb)
    have hd1' : Desc h hk0 hk a t q c x
        (Dval h hk0 hk s hs hsk (Nat.le_of_lt l1) (Nat.le_trans (Nat.le_of_lt l2) h2) ea et c x) :=
      ⟨s, a1, _, hs, hsk, Nat.le_of_lt l1, Nat.le_trans (Nat.le_of_lt l2) h2, ea, et,
        fun h1' h2' => hz h1' (Nat.lt_trans h2' htb), ((Xv h t).obj (q : Nat)).refl _⟩
    have m1 := desc_unique h hk0 hk hd1 hd1'
    match hd2 with
    | hd2 =>
      have hd2' : Desc h hk0 hk t b q c y1
          (Dval h hk0 hk s hs hsk (Nat.le_of_lt l2) h2 et eb c y1) :=
        ⟨s, _, b1, hs, hsk, Nat.le_of_lt l2, h2, et, eb,
          fun h1' h2' => hz (Nat.lt_trans hat h1') h2', ((Xv h b).obj (q : Nat)).refl _⟩
      have m2 := desc_unique h hk0 hk hd2 hd2'
      have m3 : ((Xv h b).obj (q : Nat)).eqv
          (Dval h hk0 hk s hs hsk (Nat.le_of_lt l2) h2 et eb c y1)
          (Dval h hk0 hk s hs hsk (Nat.le_of_lt l2) h2 et eb c
            (Dval h hk0 hk s hs hsk (Nat.le_of_lt l1) (Nat.le_trans (Nat.le_of_lt l2) h2) ea et c x)) :=
        dval_eqv h hk0 hk s hs hsk _ h2 et eb (fun _ _ _ _ _ => rfl) m1
      have m4 : ((Xv h b).obj (q : Nat)).eqv
          (Dval h hk0 hk s hs hsk h1 h2 ea eb c x)
          (Dval h hk0 hk s hs hsk (Nat.le_of_lt l2) h2 et eb c
            (Dval h hk0 hk s hs hsk (Nat.le_of_lt l1) (Nat.le_trans (Nat.le_of_lt l2) h2) ea et c x)) := by
        generalize dg (Nat.pred s) t = t1 at et l1 l2
        subst et; subst ea; subst eb
        exact (yF h hk0 hk s hs hsk).comp a1 t1 b1 l1 l2 h2 q ⟨fun u => c (sk s u)⟩ x (fun r hr => hc r hr)
      ((Xv h b).obj (q : Nat)).trans hv (((Xv h b).obj (q : Nat)).trans m4
        (((Xv h b).obj (q : Nat)).symm (((Xv h b).obj (q : Nat)).trans m2 m3)))

/-- phi_ab for (a, b) /= (0, n + 2): the face value -/
def Phi1 (Kw : ClW.{w}) (a b : Nat) (hab : a ≤ b) (hb : b ≤ n + 2) (hne : 0 < a ∨ b < n + 2) :
    PNat (SProd (CubeS.{w} a b) (Xv h a)) (Xv h b) where
  app q z := Kw.ch (Desc h hk0 hk a b q z.1.down z.2) (desc_ex h hk0 hk hab hb hne z.1.down z.2)
  app_eqv q {z z'} e := desc_unique h hk0 hk
    (desc_eqv h hk0 hk e.1 e.2 (((Xv h b).obj (q : Nat)).refl _) (Kw.ch_spec _ (desc_ex h hk0 hk hab hb hne z.1.down z.2)))
    (Kw.ch_spec _ (desc_ex h hk0 hk hab hb hne z'.1.down z'.2))
  nat {_ _} g z := desc_unique h hk0 hk
    (Kw.ch_spec _ (desc_ex h hk0 hk hab hb hne (fun u => dComp g (z.1.down u)) (mp (Xv h a) g z.2)))
    (desc_mp h hk0 hk g (Kw.ch_spec _ (desc_ex h hk0 hk hab hb hne z.1.down z.2)))

theorem phi1_spec (Kw : ClW.{w}) {a b : Nat} (hab : a ≤ b) (hb : b ≤ n + 2) (hne : 0 < a ∨ b < n + 2) {q : Nat}
    (c : Nat → DHom q 1) (x : ((Xv h a).obj (q : Nat)).car) :
    Desc h hk0 hk a b q c x ((Phi1 h hk0 hk Kw a b hab hb hne).app q (⟨c⟩, x)) :=
  Kw.ch_spec _ (desc_ex h hk0 hk hab hb hne c x)

end phi1

end IC

end Found

#print axioms Found.IC.desc_comp
#print axioms Found.IC.Phi1
#print axioms Found.IC.phi1_spec
