
import sqlite3
import os

db_path = "cerbyd.db"

print("Database exists:", os.path.exists(db_path))

conn = sqlite3.connect(db_path)
cursor = conn.cursor()

cursor.execute("SELECT name FROM sqlite_master WHERE type='table'")

print("\nDatabase tables:")
for table in cursor.fetchall():
    print("-", table[0])

conn.close()
print("\nDatabase check complete.")
