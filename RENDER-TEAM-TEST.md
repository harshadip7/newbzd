# Bazaar Diary web team test on Render

This package contains the current web application, its database schema and audit migrations, and the generic SVSoft importer. It starts with a new PostgreSQL database called `bazaardiary_team_qa`. Create test firms and enter sample data after signing in.

## Deploy

1. Extract this ZIP into a **new private Git repository**. Commit the contents so that `render.yaml`, `Dockerfile` and `package.json` are all at the repository root.
2. In Render, select **New → Blueprint**, connect that repository, and review the web service and PostgreSQL resources before creating them. Set `STAGING_SUPERADMIN_PASSWORD` to a new strong password of 16–72 UTF-8 bytes. The Blueprint generates the database-role passwords and session secret.
3. Wait for the web service to become healthy. Open its `onrender.com` URL and sign in as `bazaar-team-admin` with the password you set. The first run creates the account. Changing the bootstrap password after the account exists does not reset it.
4. Under **Super Admin → Businesses**, create and activate a separate synthetic test firm. Enable **Sales Patti** and, under **Modules Permission**, **Direct Sale** if the team needs it. Share the test-firm credentials privately, approve the testers’ devices if prompted, and give the team the staging URL.

## What to test

- Purchase & Sale, including stock-linked sales, and Direct Sale, including a multi-customer batch and multi-item bills.
- Reports, Cash and Container History, and English and Hindi bills, including four-up printing.
- Generic migration with a synthetic SVSoft ZIP. The container includes Python and the PostgreSQL client. This package omits the deployment-specific remigration inputs and customer archives.

## Database and storage

Use a fresh, dedicated PostgreSQL 17 instance. The bootstrap connection must own the database, be able to create roles, and manage the dedicated audit schema. If your PostgreSQL provider restricts role creation, use a dedicated staging PostgreSQL endpoint with those privileges, with database name `bazaardiary_team_qa`, and set `STAGING_DATABASE_ADMIN_URL` to its connection URL. Do not point this service at a production database. Render database connection details are available from its database Info page.

The Blueprint selects Render’s Free plans for short-lived team testing. Render’s Free Postgres expires after 30 days and Free Web Services can sleep. Uploaded files and temporary import files on the web service’s filesystem are ephemeral. Use the PostgreSQL records to verify completed migrations, and keep the original synthetic test ZIP outside the service in case you need to upload it again. Review Render’s current limits before creating resources.

Render references

- [Blueprints](https://render.com/docs/infrastructure-as-code)
- [Using Docker](https://render.com/docs/docker)
- [PostgreSQL setup](https://render.com/docs/postgresql-creating-connecting)
- [Free plan limits](https://render.com/docs/free)
