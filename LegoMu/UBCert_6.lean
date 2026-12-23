module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_6 : checkGFRangeFast 432 504 = true := by decide +kernel
lemma gp_shard_6 : checkGPRangeFast 408 476 = true := by decide +kernel

end LegoMu.UBCert
