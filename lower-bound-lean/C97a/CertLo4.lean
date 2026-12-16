module

public import C97a.CertLoCore
import C97a.CertLo2

@[expose] public section

namespace ErdosC97a

lemma loBlock_20 : checkLoBlock4 20 = true := by decide +kernel
lemma loBlock_21 : checkLoBlock4 21 = true := by decide +kernel
lemma loBlock_22 : checkLoBlock4 22 = true := by decide +kernel
lemma loBlock_23 : checkLoBlock4 23 = true := by decide +kernel
lemma loBlock_24 : checkLoBlock4 24 = true := by decide +kernel

end ErdosC97a
