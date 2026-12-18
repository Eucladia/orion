TEST_DEF(command_line_option_basic_parsing, t) {
  String8List args = STRING8_LIST_FROM_C_STRS(
    t->arena, "--foo=a", "-foo=b", "--FOO=c", "--foo", "d", "--foo=", "e", "foo=f"
  );
  CommandLineArgSpec spec[] = {
    COMMAND_LINE_SPEC_OPT("foo", SingleValue),
  };
  CommandLine cmd_line
    = command_line_parse_from_string8_list(t->arena, args, spec, ARRAY_COUNT(spec));

  EXPECT_TRUE(t, cmd_line.ignored.node_count == 0);
  EXPECT_TRUE(t, cmd_line.inputs.node_count == 0);
  EXPECT_TRUE(t, cmd_line.parsed_options_count == 1);

  String8 foo_opt = command_line_option_string8(&cmd_line, STRING8_LIT("foo"));

  EXPECT_TRUE(t, foo_opt.count > 0);
  // The value should be the most recent input
  EXPECT_EQ_STRING8(t, foo_opt, STRING8_LIT("f"));

  String8List got_vals = command_line_option_string8_list(&cmd_line, STRING8_LIT("foo"));
  String8List exp_vals = STRING8_LIST_FROM_C_STRS(t->arena, "a", "b", "c", "d", "e", "f");

  EXPECT_EQ_STRING8_LIST(t, got_vals, exp_vals);
}

TEST_DEF(command_line_option_value_parsing, t) {
  // ----- Single-value parsing
  {
    String8List args          = STRING8_LIST_FROM_C_STRS(t->arena, "--out", "a.bin,b.bin");
    CommandLineArgSpec spec[] = {
      COMMAND_LINE_SPEC_OPT("out", SingleValue),
    };
    CommandLine cmd_line
      = command_line_parse_from_string8_list(t->arena, args, spec, ARRAY_COUNT(spec));

    EXPECT_TRUE(t, cmd_line.ignored.node_count == 0);
    EXPECT_TRUE(t, cmd_line.inputs.node_count == 0);
    EXPECT_TRUE(t, cmd_line.parsed_options_count == 1);

    String8 out_opt = command_line_option_string8(&cmd_line, STRING8_LIT("out"));

    EXPECT_TRUE(t, out_opt.count > 0);
    EXPECT_EQ_STRING8(t, out_opt, STRING8_LIT("a.bin,b.bin"));

    String8List got_vals = command_line_option_string8_list(&cmd_line, STRING8_LIT("out"));
    String8List exp_vals = STRING8_LIST_FROM_C_STRS(t->arena, "a.bin,b.bin");

    EXPECT_EQ_STRING8_LIST(t, got_vals, exp_vals);
  }
  // ----- Multi-value parsing
  {
    String8List args = STRING8_LIST_FROM_C_STRS(t->arena, "--out", "a.bin,,b.bin,", "--out=c.bin");
    CommandLineArgSpec spec[] = {
      COMMAND_LINE_SPEC_OPT("out", MultiValue),
    };
    CommandLine cmd_line
      = command_line_parse_from_string8_list(t->arena, args, spec, ARRAY_COUNT(spec));

    EXPECT_TRUE(t, cmd_line.ignored.node_count == 0);
    EXPECT_TRUE(t, cmd_line.inputs.node_count == 0);
    EXPECT_TRUE(t, cmd_line.parsed_options_count == 1);

    String8 out_opt = command_line_option_string8(&cmd_line, STRING8_LIT("out"));

    EXPECT_TRUE(t, out_opt.count > 0);
    EXPECT_EQ_STRING8(t, out_opt, STRING8_LIT("c.bin"));

    String8List got_vals = command_line_option_string8_list(&cmd_line, STRING8_LIT("out"));
    String8List exp_vals = STRING8_LIST_FROM_C_STRS(t->arena, "a.bin", "b.bin", "c.bin");

    EXPECT_EQ_STRING8_LIST(t, got_vals, exp_vals);
  }
}

TEST_DEF(command_line_flag_option_positional, t) {
  String8List args = STRING8_LIST_FROM_C_STRS(
    t->arena, "--verbose", "a.asm", "--out", "out.bin", "b.asm", "--help=me"
  );
  CommandLineArgSpec spec[] = {
    COMMAND_LINE_SPEC_OPT("verbose", Flag),
    COMMAND_LINE_SPEC_OPT("out", SingleValue),
    COMMAND_LINE_SPEC_OPT("help", SingleValue),
  };
  CommandLine cmd_line
    = command_line_parse_from_string8_list(t->arena, args, spec, ARRAY_COUNT(spec));

  EXPECT_TRUE(t, cmd_line.ignored.node_count == 0);
  EXPECT_TRUE(t, cmd_line.inputs.node_count == 2);
  EXPECT_TRUE(t, cmd_line.parsed_options_count == 3);

  String8 verbose_opt = command_line_option_string8(&cmd_line, STRING8_LIT("verbose"));
  String8 out_opt     = command_line_option_string8(&cmd_line, STRING8_LIT("out"));
  String8 help_opt    = command_line_option_string8(&cmd_line, STRING8_LIT("help"));

  // Verbose should exist, but be an empty string since it's a flag
  EXPECT_TRUE(t, command_line_has_option(&cmd_line, STRING8_LIT("verbose")));
  EXPECT_TRUE(t, verbose_opt.count == 0);
  EXPECT_EQ_STRING8(t, out_opt, STRING8_LIT("out.bin"));
  EXPECT_EQ_STRING8(t, help_opt, STRING8_LIT("me"));

  String8List got_vals = cmd_line.inputs;
  String8List exp_vals = STRING8_LIST_FROM_C_STRS(t->arena, "a.asm", "b.asm");

  EXPECT_EQ_STRING8_LIST(t, got_vals, exp_vals);
}

TEST_DEF(command_line_input_arg_separator, t) {
  String8List args
    = STRING8_LIST_FROM_C_STRS(t->arena, "--verbose", "--", "--out=foo", "-v", "file.asm");
  CommandLineArgSpec spec[] = {
    COMMAND_LINE_SPEC_OPT("verbose", Flag),
  };
  CommandLine cmd_line
    = command_line_parse_from_string8_list(t->arena, args, spec, ARRAY_COUNT(spec));

  EXPECT_TRUE(t, cmd_line.ignored.node_count == 0);
  EXPECT_TRUE(t, cmd_line.inputs.node_count == 3);
  EXPECT_TRUE(t, cmd_line.parsed_options_count == 1);

  String8 verbose_opt = command_line_option_string8(&cmd_line, STRING8_LIT("verbose"));

  EXPECT_TRUE(t, command_line_has_option(&cmd_line, STRING8_LIT("verbose")));
  EXPECT_TRUE(t, verbose_opt.count == 0);

  String8List got_vals = cmd_line.inputs;
  String8List exp_vals = STRING8_LIST_FROM_C_STRS(t->arena, "--out=foo", "-v", "file.asm");

  EXPECT_EQ_STRING8_LIST(t, got_vals, exp_vals);
}

TEST_DEF(command_line_unknown_args, t) {
  String8List args
    = STRING8_LIST_FROM_C_STRS(t->arena, "--tyop", "--out", "--list=,,,", "--verbose");
  CommandLineArgSpec spec[] = {
    COMMAND_LINE_SPEC_OPT("verbose", Flag),
    COMMAND_LINE_SPEC_OPT("typo", Flag),
    COMMAND_LINE_SPEC_OPT("out", SingleValue),
    COMMAND_LINE_SPEC_OPT("list", MultiValue),
  };
  CommandLine cmd_line
    = command_line_parse_from_string8_list(t->arena, args, spec, ARRAY_COUNT(spec));

  EXPECT_TRUE(t, cmd_line.ignored.node_count == 3);
  EXPECT_TRUE(t, cmd_line.inputs.node_count == 0);
  EXPECT_TRUE(t, cmd_line.parsed_options_count == 1);

  EXPECT_TRUE(t, !command_line_has_option(&cmd_line, STRING8_LIT("typo")));
  EXPECT_TRUE(t, !command_line_has_option(&cmd_line, STRING8_LIT("out")));
  EXPECT_TRUE(t, !command_line_has_option(&cmd_line, STRING8_LIT("list")));
  EXPECT_TRUE(t, command_line_has_option(&cmd_line, STRING8_LIT("verbose")));

  String8List got_vals = cmd_line.ignored;
  String8List exp_vals = STRING8_LIST_FROM_C_STRS(t->arena, "--tyop", "--out", "--list=,,,");

  EXPECT_EQ_STRING8_LIST(t, got_vals, exp_vals);
}

TEST_DEF(command_line_empty, t) {
  String8List args          = { 0 };
  CommandLineArgSpec spec[] = {
    COMMAND_LINE_SPEC_OPT("values", MultiValue),
  };
  CommandLine cmd_line
    = command_line_parse_from_string8_list(t->arena, args, spec, ARRAY_COUNT(spec));

  EXPECT_TRUE(t, cmd_line.ignored.node_count == 0);
  EXPECT_TRUE(t, cmd_line.inputs.node_count == 0);
  EXPECT_TRUE(t, cmd_line.parsed_options_count == 0);

  EXPECT_TRUE(t, !command_line_has_option(&cmd_line, STRING8_LIT("values")));
}

TestCase COMMAND_LINE_TESTS[] = {
  TEST_CASE(command_line_option_basic_parsing),   TEST_CASE(command_line_option_value_parsing),
  TEST_CASE(command_line_flag_option_positional), TEST_CASE(command_line_input_arg_separator),
  TEST_CASE(command_line_unknown_args),           TEST_CASE(command_line_empty),
};
