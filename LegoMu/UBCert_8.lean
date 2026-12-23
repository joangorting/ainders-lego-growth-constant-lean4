module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_8 : checkGFRangeFast 576 648 = true := by decide +kernel
lemma gp_shard_8 : checkGPRangeFast 544 612 = true := by decide +kernel

end LegoMu.UBCert
